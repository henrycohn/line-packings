module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box224.Bounds

/-! # Motion replay on coherence interval 224
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box224_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram1_right.bind (run (encodedSigns sides) 32 0xb197b186978591857593918398537382867298b187b1b891b8717651534175316531872173106310b1a843a681a6918571a43154b89391839853a153a7b16351435153416021a1302130))).map Grid.toRows)
private def box224_gram51_run0 : Option (Grid 12) := box224_gram51_run0Rows.map Grid.ofRows
private theorem box224_gram51_run0_eq : (box224_gram1_right.bind (run (encodedSigns sides) 32 0xb197b186978591857593918398537382867298b187b1b891b8717651534175316531872173106310b1a843a681a6918571a43154b89391839853a153a7b16351435153416021a1302130)) = box224_gram51_run0 := by decide +kernel

private def box224_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box224_gram51_run0.bind (run (encodedSigns sides) 5 0xb197b186978591857593))).map Grid.toRows)
private def box224_gram51_run32 : Option (Grid 12) := box224_gram51_run32Rows.map Grid.ofRows
private theorem box224_gram51_run32_eq : (box224_gram51_run0.bind (run (encodedSigns sides) 5 0xb197b186978591857593)) = box224_gram51_run32 := by decide +kernel

private theorem box224_gram51_run : box224_gram1_right.bind (run (encodedSigns sides) 37 0xb197b186978591857593918398537382867298b187b1b891b8717651534175316531872173106310b1a843a681a6918571a43154b89391839853a153a7b16351435153416021a1302130) = box224_gram51_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0xb197b186978591857593918398537382867298b187b1b891b8717651534175316531872173106310b1a843a681a6918571a43154b89391839853a153a7b16351435153416021a1302130 box224_gram51_run0_eq (box224_gram51_run32_eq)

def box224_gram51 : Tree 12 := .close 37 0xb197b186978591857593918398537382867298b187b1b891b8717651534175316531872173106310b1a843a681a6918571a43154b89391839853a153a7b16351435153416021a1302130
theorem box224_gram51_checked : box224_gram51.checkToFrom (encodedSigns sides) (finish box224Bounds) box224_gram1_right = true :=
  Tree.checkToFrom_close_eq box224_gram51_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
