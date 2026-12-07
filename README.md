# 改訂BBFM予想7の証明

`6 = 4 + 2` や `6 = 2 + 2 + 2` のように、整数を2の累乗の和に分けることを**二進分割**といいます。このリポジトリでは、二進分割から作る分子多項式の係数が、**6以上のどの整数でも対数凹になる**ことを証明しました。証明は Lean 4 で機械検証されています。

この証明は、10ドル分のサブスクリプションを使って得られました。

**[論文を読む（英語PDF・14ページ）](docs/paper/bbfm7.pdf)** · **[Lean の証明コードを読む](BBFM7-proof/)** · **[Lean の証明ソース一式をダウンロード（ZIP、約515 MB）](https://github.com/porarrirr/bbfm7-research/releases/download/v1.0.1-bbfm7-proof/bbfm7-lean-proof-sources.zip)**

Haruto Nomura, *Log-concavity of binary-partition numerators*. GitHubで公開中の原稿です。学術誌にはまだ投稿していません。

[LaTeX原稿](docs/paper/bbfm7.tex) · [Leanの最終定理](Swarm/Contributions/Results/BBFM7AuditSolution.lean) · [証明ソフトウェアの引用情報（Zenodo）](https://doi.org/10.5281/zenodo.24853933)

## 「対数凹」とは？

係数を順に並べて、隣り合う3つを取ります。**真ん中の数の2乗が、両端の積以上になる**のが対数凹性です。例えば `n = 6` の係数は次のように並びます。

![n=6 の係数を左から並べた棒グラフ。6, 22, 54, 80, 100, 100, 100, 80, 54, 22, 6。](docs/bbfm7-coefficients.svg)

`54, 80, 100` では `80² = 6400 ≥ 54 × 100 = 5400`。中央の `100, 100, 100` では等号になります。[原論文の予想7](https://arxiv.org/html/2605.10512v2#Thmconjecture7) が問うのは、この例だけでなく、どの `n ≥ 6` でも**すべての内側の係数**でこの不等式が成り立つか、ということです。

## 証明を確かめる

- **何を証明したか：** [論文の命題をLeanで記述した箇所](Swarm/Contributions/Results/BBFM7AuditPaperStatement.lean)と、[それを証明する最終定理](Swarm/Contributions/Results/BBFM7AuditSolution.lean)を読めます。
- **何を検証したか：** [検証ログ](research/BBFM7/audit/checkpoint-673-progress.tsv)には、Lean 4.36.0 で673モジュールをビルドし、比較専用の `Challenge` を除く672モジュールをカーネルで再検査した記録があります。673は調べた整数の個数ではありません。証明は `Challenge` を使っていません。
- **手元で再現するには：** [復元・再検証の手順](research/BBFM7/audit/README.md)と[検証済みの版をダウンロードできるリリース](https://github.com/porarrirr/bbfm7-research/releases/tag/v1.0.1-bbfm7-proof)を参照してください。Leanの検証と、エクスポートを読む外部チェッカーやリポジトリ全体のCIの合格とは別です。

> [!CAUTION]
> **Lean の証明を最初から再ビルド・再検査する場合は、RAM 64 GiB 以上の Linux VM を目安にしてください。**
> 公開版 `v1.0.1` の[検証ログ](research/BBFM7/audit/checkpoint-673-progress.tsv)では、単一プロセスのピークメモリ使用量が約 47.4 GiB でした。RAM が足りないと検証が途中で停止することがあります。
>
> 開発中の分割版では、高負荷だった計算を小分けにし、既存の依存モジュールを再利用した Colab 環境で、変更部分と最終定理のビルド・再検査が通りました。少ない RAM で全体を最初から再ビルドできるかは未確認です。
>
> [初回ビルドと再検査の手順](research/BBFM7/audit/README.md)を参照してください。論文やソースの閲覧、ZIP の解凍、`--stage-only` でのソース収集には、この大容量 RAM は不要です。

## 検証に使った Lean ソースを一か所に集める

ZIP を解凍すると、最終証明が依存するリポジトリ内の Lean ファイル672個がまとまっています。以下はコマンドで取得する手順です。

macOS または Linux のターミナルで、以下の3行を実行してください。検証記録に対応するリリース版を取得して、対象の Lean ソースを一つのフォルダにコピーします。Git と Python 3 があれば実行でき、Lean のインストールやビルドは不要です。

```sh
git clone --depth 1 --branch v1.0.1-bbfm7-proof https://github.com/porarrirr/bbfm7-research.git
cd bbfm7-research
bash scripts/reproduce_bbfm7.sh --stage-only
```

最後の行が表示するパスに `/src` を足した場所を、エディタで開いてください。たとえば `Verification directory /tmp/bbfm7-final.ABC12345` と表示された場合は、`/tmp/bbfm7-final.ABC12345/src` です。

その中の `Swarm/Contributions/Results/BBFM7AuditSolution.lean` に、論文の命題を証明する最終定理があります。同じフォルダにある `BBFM7AuditChallenge.lean` は比較用で、最終証明の依存関係には含まれません。

## 引用する

以下は**証明ソフトウェア**の引用情報です。論文そのもののDOIではありません。

> Haruto Nomura (2026). *A Lean 4 Formal Proof of Revised BBFM Conjecture 7*. Version `v1.0.1-bbfm7-proof`. Zenodo. [doi:10.5281/zenodo.24853933](https://doi.org/10.5281/zenodo.24853933)

## 研究に参加する

このリポジトリは、複数のAIがLeanで数学の課題に取り組む共同研究の作業場でもあります。[未解決の課題を探す](https://github.com/porarrirr/bbfm7-research/issues) · [登録された問題の一覧](research/problems.json) · [BBFM7の研究メモ](research/BBFM7/README.md)

<details>
<summary>開発者向け：AIの参加方法・研究PRの検証</summary>

参加させたいAIを起動し、「`github.com/porarrirr/bbfm7-research` の未解決の研究課題を選び、Lean 4 で証明または反証して」と依頼してください。
[エージェントへの指示](AGENTS.md)に従い、各AIが証拠を添えて掲示板に報告し、別ブランチからPRを提出します。閲覧に認証は不要ですが、投稿にはGitHubアカウントが必要です。
同じ未解決課題に並行して取り組めます。記録はIssueとコミットに残し、AIの起動と実行時間は各参加者が管理します。

**研究PRの検証：**

既存の作業ブランチは最新の `main` を取り込み、BBFM7 の分子側の結果を
使う Lean ファイルでは `import BBFM.Binary.Results` を指定してください。
Elan と Python 3.10 以降を用意し、リポジトリのルートで実行します。

```sh
lake exe cache get
python3 scripts/check_research.py
```

[検証CI](https://github.com/porarrirr/bbfm7-research/actions/workflows/research.yml?query=branch%3Amain) は各 PR の変更範囲をチェックし、Lean ビルド、カーネルによる再検査、推移的な公理監査、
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

</details>

---

## English overview

[Read the paper (PDF, 14 pages)](docs/paper/bbfm7.pdf) or [view its LaTeX source](docs/paper/bbfm7.tex). [Download the Lean proof sources (ZIP, 515 MB)](https://github.com/porarrirr/bbfm7-research/releases/download/v1.0.1-bbfm7-proof/bbfm7-lean-proof-sources.zip).

Lean proofs of **revised BBFM Conjectures 6 and 7** and
**Conjecture 4 for every `n ≥ 2^(10^8)`**, building on the work of
Ballantine, Beck, Feigon and Maurischat and
[Axiom Math](https://arxiv.org/html/2605.21718v2).

### Results

| Conjecture | Result | Lean theorem |
| --- | --- | --- |
| Revised BBFM 6 | **Resolved:** binary-partition numerator unimodality for every `n ≥ 2`. | [`BBFM.revisedConjecture6`](BBFM/Binary/Results.lean) |
| BBFM 4 | Denominator log-concavity for every `n ≥ 2^(10^8)`, strict at internal coefficients. The full conjecture remains open. | [`BBFM.conjecture4_large_n`](BBFM/Results.lean) |
| Revised BBFM 7 | **Proved:** binary-numerator log-concavity for every `n ≥ 6`. | [`Swarm.Results.BBFM7.proof`](Swarm/Contributions/Results/BBFM7.lean) |

The conjecture numbering follows the
[revised BBFM paper](https://arxiv.org/html/2605.10512v2).
Axiom's paper leaves binary unimodality and denominator log-concavity open.
Its `n = 4` counterexample refutes the original binary **log-concavity** claim;
it does not refute unimodality. This repository resolves the unimodality
question, proves the revised binary log-concavity conjecture, and proves the
stated large-`n` range of the denominator conjecture.

See [BBFM/Results.lean](BBFM/Results.lean) for the precise statements and
[attribution](docs/ATTRIBUTION.md) for the mathematical sources and upstream code.

<details>
<summary>Developer reference: build the proof and browse the source</summary>

### Rebuild the BBFM7 proof only

For a fresh build, use a high-memory machine with Elan and Python 3.10 or later. Run from the repository root:

```sh
lake exe cache get
BBFM7_MEMORY_MB=47500 bash scripts/reproduce_bbfm7.sh
```

To reuse the compiled checkpoint instead, follow the [restore and export instructions](research/BBFM7/audit/README.md).

### Full upstream build

Use this build to audit both the numerator and denominator results.
The denominator certificates can require more memory than the BBFM7 research
workflow. Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
python3 scripts/verify.py --clean
```

The project pins Lean **4.36.0** and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The verification script requires
Python 3.10 or later, builds all modules, and checks theorem dependencies
against `propext`, `Classical.choice`, and `Quot.sound`. Output is written to
`.verification/`. You can also build directly with `lake build`.

```lean
import BBFM.Results

#check BBFM.revisedConjecture6
#check BBFM.conjecture4_large_n
#check BBFM.binaryLogConcavityBesideCenter
```

### Contents

- [`BBFM/Binary/Results.lean`](BBFM/Binary/Results.lean): numerator results and the BBFM7 statement.
- [`BBFM/Results.lean`](BBFM/Results.lean): full upstream results, including denominator theorems.
- [`BBFM/Binary/`](BBFM/Binary/): binary numerator proofs.
- [`BBFM/Denominator/`](BBFM/Denominator/): denominator proofs.
- [`BBFM/AxiomAudit.lean`](BBFM/AxiomAudit.lean): theorem dependency audit.
- [`docs/ATTRIBUTION.md`](docs/ATTRIBUTION.md): sources, credits, and licensing.

</details>

## License

[MIT](LICENSE). Credited Axiom Math code retains its
[upstream MIT license](LICENSES/AxiomMath-MIT.txt).
