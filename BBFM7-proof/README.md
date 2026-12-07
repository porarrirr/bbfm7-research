# 改訂BBFM予想7の Lean 証明

改訂BBFM予想7の Lean 証明の本体は [`Swarm/Contributions/`](../Swarm/Contributions/) にあります。有限範囲の計算証明は [`research/BBFM7/certificates/`](../research/BBFM7/certificates/) にあります。

証明の流れを読むなら、[証明本体の組み立て](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L103)から始めてください。範囲ごとに得た不等式をつなぎ、[予想7全体を導く定理](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L126)にまとめています。

**[Lean の証明ソース一式をダウンロード（ZIP、約515 MB）](https://github.com/porarrirr/bbfm7-research/releases/download/v1.0.1-bbfm7-proof/bbfm7-lean-proof-sources.zip)**

解凍すると最終定理と依存するリポジトリ内の Lean ファイル672個をまとめて読めます。最初に開くファイルは `Swarm/Contributions/Results/BBFM7AuditSolution.lean` です。同じソースは下の[コマンド](#検証に使った-lean-ソースを一か所に集める)でも取得できます。

| 読みたいもの | GitHub 上のソース |
| --- | --- |
| 論文の命題とその証明 | [対数凹性の定義](../Swarm/Contributions/Results/BBFM7AuditPaperStatement.lean#L64-L68) · [論文の命題を証明する定理](../Swarm/Contributions/Results/BBFM7AuditSolution.lean#L6-L8) |
| 大きな `n` に対する解析的証明 | [傾きが小さい場合](../Swarm/Contributions/BBFM7ActualCellRateSeam.lean#L31) · [傾きが中程度の場合](../Swarm/Contributions/BBFM7ModerateUnconditionalLC.lean#L25) · [その他の範囲を含む組み立て](../Swarm/Contributions/BBFM7FinalCoverageAssembly.lean#L103) |
| 有限範囲の計算証明 | [有限範囲をまとめる定理](../research/BBFM7/certificates/FinalFiniteInterior.lean#L11) · [計算証明のファイル一覧](../research/BBFM7/certificates/) |
| リポジトリの最終定理 | [`Swarm.Results.BBFM7.proof`](../Swarm/Contributions/Results/BBFM7.lean#L7-L10) |

> [!CAUTION]
> **Lean の証明を最初から再ビルド・再検査する場合は、RAM 64 GiB 以上の Linux VM を目安にしてください。**
> 公開版 `v1.0.1` の[検証ログ](../research/BBFM7/audit/checkpoint-673-progress.tsv)では、単一プロセスのピークメモリ使用量が約 47.4 GiB でした。RAM が足りないと検証が途中で停止することがあります。
>
> 開発中の分割版では、高負荷だった計算を小分けにし、既存の依存モジュールを再利用した Colab 環境で、変更部分と最終定理のビルド・再検査が通りました。少ない RAM で全体を最初から再ビルドできるかは未確認です。
>
> [初回ビルドと再検査の手順](../research/BBFM7/audit/README.md)を参照してください。論文やソースの閲覧、ZIP の解凍、`--stage-only` でのソース収集には、この大容量 RAM は不要です。

## 検証に使った Lean ソースを一か所に集める

macOS または Linux のターミナルで、以下の3行を実行してください。検証記録に対応するリリース版を取得して、対象の Lean ソースを一つのフォルダにコピーします。Git と Python 3 があれば実行でき、Lean のインストールやビルドは不要です。

```sh
git clone --depth 1 --branch v1.0.1-bbfm7-proof https://github.com/porarrirr/bbfm7-research.git
cd bbfm7-research
bash scripts/reproduce_bbfm7.sh --stage-only
```

最後の行が表示するパスに `/src` を足した場所を、エディタで開いてください。たとえば `Verification directory /tmp/bbfm7-final.ABC12345` と表示された場合は、`/tmp/bbfm7-final.ABC12345/src` です。

その中の `Swarm/Contributions/Results/BBFM7AuditSolution.lean` に、論文の命題を証明する最終定理があります。同じフォルダにある `BBFM7AuditChallenge.lean` は比較用で、最終証明の依存関係には含まれません。

[論文 PDF](../docs/paper/bbfm7.pdf) · [検証ログと再現手順](../research/BBFM7/audit/README.md) · [検証済みの固定版（リリース）](https://github.com/porarrirr/bbfm7-research/releases/tag/v1.0.1-bbfm7-proof)
