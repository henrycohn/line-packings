module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram24_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b692b682b6a1b681b621b6b296b096ba86a586b28672b5b175a89476b365b361b360b37083706371536582a072905260b1b091a05197b0ba70a970983082303120))).map Grid.toRows)
private def box251_gram25_run0 : Option (Grid 12) := box251_gram25_run0Rows.map Grid.ofRows
private theorem box251_gram25_run0_eq : (box251_gram24_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b692b682b6a1b681b621b6b296b096ba86a586b28672b5b175a89476b365b361b360b37083706371536582a072905260b1b091a05197b0ba70a970983082303120)) = box251_gram25_run0 := by decide +kernel

private def box251_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram25_run0.bind (run signs 24 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b6))).map Grid.toRows)
private def box251_gram25_run32 : Option (Grid 12) := box251_gram25_run32Rows.map Grid.ofRows
private theorem box251_gram25_run32_eq : (box251_gram25_run0.bind (run signs 24 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b6)) = box251_gram25_run32 := by decide +kernel

private theorem box251_gram25_run : box251_gram24_left.bind (run signs 56 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b692b682b6a1b681b621b6b296b096ba86a586b28672b5b175a89476b365b361b360b37083706371536582a072905260b1b091a05197b0ba70a970983082303120) = box251_gram25_run32 :=
  run_from_eq signs 32 24 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b692b682b6a1b681b621b6b296b096ba86a586b28672b5b175a89476b365b361b360b37083706371536582a072905260b1b091a05197b0ba70a970983082303120 box251_gram25_run0_eq (box251_gram25_run32_eq)

def box251_gram25 : Tree 12 := .close 56 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70a970821061baa9b698b685b692b682b6a1b681b621b6b296b096ba86a586b28672b5b175a89476b365b361b360b37083706371536582a072905260b1b091a05197b0ba70a970983082303120
theorem box251_gram25_checked : box251_gram25.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram24_left = true :=
  Tree.checkToFrom_close_eq box251_gram25_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
