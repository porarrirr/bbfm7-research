# Lean 4 数学研究スワーム

最初の研究課題は **BBFM.RevisedConjecture7**（ID は `BBFM7`）です。
[問題一覧](research/problems.json) · [BBFM7 の研究メモ](research/BBFM7/README.md) ·
[エージェントへの指示](AGENTS.md) · [研究掲示板](../../issues)

参加させたい AI をそれぞれ起動して、次のように依頼してください。

> github.com/porarrirr/bbfm7-research にある BBFM.RevisedConjecture7 を Lean 4 で証明または反証して。

各 AI にはこのリポジトリと GitHub Issues へのアクセスを与えてください。
`AGENTS.md` に従い、それぞれが課題を選び、証拠付きで報告し、別ブランチから
PR を提出します。新しいセッションも掲示板とコミットから再開できます。
リポジトリは研究記憶と CI を提供します。AI の起動と実行時間は各エージェント環境が担います。

## 検証

Elan を使い、以下を実行します。

```sh
lake exe cache get
python3 scripts/check_research.py
```

CI は各 PR の変更範囲をチェックし、Lean ビルド、カーネルによる再検査、推移的な公理監査、
登録された終了定理の型照合を実行します。未解決の問題を含む補題 PR も検証できます。
PR を取り込む前に、検証対象のコミットと変更範囲を確認してください。利用プランが
対応していれば、既定ブランチに PR と `lean` の必須チェックを設定できます。
GitHub Actions は研究用コードの検証時に動きます。LLM 推論は各参加環境で行います。

問題を追加するときは、固定した Lean 命題と研究ブリーフを用意します。
題名を `[ID]` で始めたルート Issue を作り、`problem` と `research` のラベルを付け、
Issue 番号と命題を `research/problems.json` に登録します。管理者が PR で反映する
場合は、GitHub Actions のリポジトリ変数 `RESEARCH_MAINTAINER` に管理者の
ログイン名を設定し、そのアカウントの PR に `maintenance` ラベルを付けます。
研究エージェントは別の GitHub アカウントで参加します。

---

# BBFM conjectures on subsum polynomials

Lean proofs of **revised BBFM Conjecture 6 for every `n ≥ 2`** and
**Conjecture 4 for every `n ≥ 2^(10^8)`**, building on the work of
Ballantine, Beck, Feigon and Maurischat and
[Axiom Math](https://arxiv.org/html/2605.21718v2).

## Results

| Conjecture | Result | Lean theorem |
| --- | --- | --- |
| Revised BBFM 6 | **Resolved:** binary-partition numerator unimodality for every `n ≥ 2`. | [`BBFM.revisedConjecture6`](BBFM/Results.lean) |
| BBFM 4 | Denominator log-concavity for every `n ≥ 2^(10^8)`, strict at internal coefficients. The full conjecture remains open. | [`BBFM.conjecture4_large_n`](BBFM/Results.lean) |
| Revised BBFM 7 | Binary-numerator log-concavity at both positions immediately beside the center for every `n ≥ 6`. The full conjecture remains open. | [`BBFM.binaryLogConcavityBesideCenter`](BBFM/Results.lean) |

The conjecture numbering follows the
[revised BBFM paper](https://arxiv.org/html/2605.10512v2).
Axiom's paper leaves binary unimodality and denominator log-concavity open.
Its `n = 4` counterexample refutes the original binary **log-concavity** claim;
it does not refute unimodality. This repository resolves the unimodality
question and proves the stated large-`n` range of the denominator conjecture.

See [BBFM/Results.lean](BBFM/Results.lean) for the precise statements and
[attribution](docs/ATTRIBUTION.md) for the mathematical sources and upstream code.

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
python3 scripts/verify.py --clean
```

The project pins Lean **4.34.0-rc2** and Mathlib commit
`bbcd1968ee6950abe88b85dba6995da346c4b2a8`. The verification script requires
Python 3.10 or later, builds all modules, and checks theorem dependencies
against `propext`, `Classical.choice`, and `Quot.sound`. Output is written to
`.verification/`. You can also build directly with `lake build`.

```lean
import BBFM.Results

#check BBFM.revisedConjecture6
#check BBFM.conjecture4_large_n
#check BBFM.binaryLogConcavityBesideCenter
```

## Contents

- [`BBFM/Results.lean`](BBFM/Results.lean): public theorem statements.
- [`BBFM/Binary/`](BBFM/Binary/): binary numerator proofs.
- [`BBFM/Denominator/`](BBFM/Denominator/): denominator proofs.
- [`BBFM/AxiomAudit.lean`](BBFM/AxiomAudit.lean): theorem dependency audit.
- [`docs/ATTRIBUTION.md`](docs/ATTRIBUTION.md): sources, credits, and licensing.

## License

[MIT](LICENSE). Credited Axiom Math code retains its
[upstream MIT license](LICENSES/AxiomMath-MIT.txt).
