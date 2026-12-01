"""Regression tests for the memory-isolated kernel replay driver."""

import contextlib
import io
import subprocess
import unittest
from unittest.mock import call, patch

import check_research


class ReplayContributionsTest(unittest.TestCase):
    def test_replays_every_module_sequentially(self):
        modules = ["Swarm.Contributions.First", "Swarm.Contributions.Second",
                   "Swarm.Contributions.Third"]
        with patch.object(check_research, "run") as run:
            with contextlib.redirect_stdout(io.StringIO()) as output:
                check_research.replay_contributions(modules)
        self.assertEqual(run.call_args_list, [
            call("lake", "env", "leanchecker", module) for module in modules
        ])
        for index, module in enumerate(modules, 1):
            self.assertIn(f"Kernel replay {index}/{len(modules)}: {module}",
                          output.getvalue())

    def test_empty_contributions_do_not_invoke_checker(self):
        with patch.object(check_research, "run") as run:
            check_research.replay_contributions([])
        run.assert_not_called()

    def test_nonzero_exit_stops_replay_and_propagates(self):
        modules = ["Swarm.Contributions.First", "Swarm.Contributions.Second",
                   "Swarm.Contributions.Third"]
        failure = subprocess.CalledProcessError(
            -9, ["lake", "env", "leanchecker", modules[1]]
        )
        with patch.object(check_research, "run", side_effect=[None, failure]) as run:
            with contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(subprocess.CalledProcessError) as caught:
                    check_research.replay_contributions(modules)
        self.assertIs(caught.exception, failure)
        self.assertEqual(run.call_args_list, [
            call("lake", "env", "leanchecker", module) for module in modules[:2]
        ])


if __name__ == "__main__":
    unittest.main()
