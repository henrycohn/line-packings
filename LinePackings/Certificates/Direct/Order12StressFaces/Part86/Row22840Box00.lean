module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22840_0_start : Option (Grid 12) := box22840_0_startRows.map Grid.ofRows
private theorem box22840_0_start_eq : (some (angleStart row22840Pattern row22840Cuts (203787883138514, 205265626766245))) = box22840_0_start := by decide +kernel

private def box22840_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_0_start.bind (run row22840Orientation.signs 32 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173217363427532713287a1732121303210a19491742173914371323271432121303210217321303210217321303210a18421532130321043a92153327021303210))).map Grid.toRows)
private def box22840_0_gram0_run0 : Option (Grid 12) := box22840_0_gram0_run0Rows.map Grid.ofRows
private theorem box22840_0_gram0_run0_eq : (box22840_0_start.bind (run row22840Orientation.signs 32 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173217363427532713287a1732121303210a19491742173914371323271432121303210217321303210217321303210a18421532130321043a92153327021303210)) = box22840_0_gram0_run0 := by decide +kernel

private def box22840_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_0_gram0_run0.bind (run row22840Orientation.signs 19 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173))).map Grid.toRows)
private def box22840_0_gram0_run32 : Option (Grid 12) := box22840_0_gram0_run32Rows.map Grid.ofRows
private theorem box22840_0_gram0_run32_eq : (box22840_0_gram0_run0.bind (run row22840Orientation.signs 19 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173)) = box22840_0_gram0_run32 := by decide +kernel

private theorem box22840_0_gram0_run : box22840_0_start.bind (run row22840Orientation.signs 51 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173217363427532713287a1732121303210a19491742173914371323271432121303210217321303210217321303210a18421532130321043a92153327021303210) = box22840_0_gram0_run32 :=
  run_from_eq row22840Orientation.signs 32 19 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173217363427532713287a1732121303210a19491742173914371323271432121303210217321303210217321303210a18421532130321043a92153327021303210 box22840_0_gram0_run0_eq (box22840_0_gram0_run32_eq)

def box22840_0_gram0 : Tree 12 := .close 51 0xb783b762b35287a1b2a1ba8176815371a27173212130321061a9b185a1749174619385738173217363427532713287a1732121303210a19491742173914371323271432121303210217321303210217321303210a18421532130321043a92153327021303210
private theorem box22840_0_gram0_checked : box22840_0_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_0_start = true :=
  Tree.checkToFrom_close_eq box22840_0_gram0_run (by decide +kernel)

def box22840_0 : CoherenceTree 12 := .box box22840_0_gram0

theorem box22840_0_checked : box22840_0.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22840_0_gram0)
    box22840_0_start_eq box22840_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
