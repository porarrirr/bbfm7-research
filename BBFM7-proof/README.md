# 改訂BBFM予想7の Lean 証明

改訂BBFM予想7の Lean 証明の本体は [`Swarm/Contributions/`](../Swarm/Contributions/) にあります。有限範囲の計算証明は [`research/BBFM7/certificates/`](../research/BBFM7/certificates/) にあります。

証明の流れを読むなら、[証明本体の組み立て](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L103)から始めてください。範囲ごとに得た不等式をつなぎ、[予想7全体を導く定理](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L126)にまとめています。

| 読みたいもの | GitHub 上のソース |
| --- | --- |
| 論文の命題とその証明 | [対数凹性の定義](../Swarm/Contributions/Results/BBFM7AuditPaperStatement.lean#L64-L68) · [論文の命題を証明する定理](../Swarm/Contributions/Results/BBFM7AuditSolution.lean#L6-L8) |
| 大きな `n` に対する解析的証明 | [傾きが小さい場合](../Swarm/Contributions/BBFM7ActualCellRateSeam.lean#L31) · [傾きが中程度の場合](../Swarm/Contributions/BBFM7ModerateUnconditionalLC.lean#L25) · [その他の範囲を含む組み立て](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L103) |
| 有限範囲の計算証明 | [有限範囲をまとめる定理](../research/BBFM7/certificates/FinalFiniteInterior.lean#L11) · [計算証明のファイル一覧](../research/BBFM7/certificates/) |
| リポジトリの最終定理 | [`Swarm.Results.BBFM7.proof`](../Swarm/Contributions/Results/BBFM7.lean#L7-L10) |

[論文 PDF](../docs/paper/bbfm7.pdf) · [検証ログと再現手順](../research/BBFM7/audit/README.md) · [検証済みの固定版（リリース）](https://github.com/porarrirr/bbfm7-research/releases/tag/v1.0.1-bbfm7-proof)
