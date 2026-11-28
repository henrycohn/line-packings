module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box22008_0_start : Option (Grid 12) := box22008_0_startRows.map Grid.ofRows
private theorem box22008_0_start_eq : (some (angleStart row22008Pattern row22008Cuts (203787883138514, 204526754952379))) = box22008_0_start := by decide +kernel

private def box22008_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_0_start.bind (run row22008Orientation.signs 32 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130321043a9a9b8a3b853979276a2b586957395b29591859875b375a793a5939573985397532153502192402130321073b895b7b397738521533251946021303210))).map Grid.toRows)
private def box22008_0_gram0_run0 : Option (Grid 12) := box22008_0_gram0_run0Rows.map Grid.ofRows
private theorem box22008_0_gram0_run0_eq : (box22008_0_start.bind (run row22008Orientation.signs 32 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130321043a9a9b8a3b853979276a2b586957395b29591859875b375a793a5939573985397532153502192402130321073b895b7b397738521533251946021303210)) = box22008_0_gram0_run0 := by decide +kernel

private def box22008_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_0_gram0_run0.bind (run row22008Orientation.signs 31 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130))).map Grid.toRows)
private def box22008_0_gram0_run32 : Option (Grid 12) := box22008_0_gram0_run32Rows.map Grid.ofRows
private theorem box22008_0_gram0_run32_eq : (box22008_0_gram0_run0.bind (run row22008Orientation.signs 31 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130)) = box22008_0_gram0_run32 := by decide +kernel

private theorem box22008_0_gram0_run : box22008_0_start.bind (run row22008Orientation.signs 63 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130321043a9a9b8a3b853979276a2b586957395b29591859875b375a793a5939573985397532153502192402130321073b895b7b397738521533251946021303210) = box22008_0_gram0_run32 :=
  run_from_eq row22008Orientation.signs 32 31 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130321043a9a9b8a3b853979276a2b586957395b29591859875b375a793a5939573985397532153502192402130321073b895b7b397738521533251946021303210 box22008_0_gram0_run0_eq (box22008_0_gram0_run32_eq)

def box22008_0_gram0 : Tree 12 := .close 63 0x21a4a294a194a16492a3a693a1936193914343a263724381943184219460213032108276867591a421a4a1939083a273a253825391536592805150312130321043a9a9b8a3b853979276a2b586957395b29591859875b375a793a5939573985397532153502192402130321073b895b7b397738521533251946021303210
private theorem box22008_0_gram0_checked : box22008_0_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_0_start = true :=
  Tree.checkToFrom_close_eq box22008_0_gram0_run (by decide +kernel)

def box22008_0 : CoherenceTree 12 := .box box22008_0_gram0

theorem box22008_0_checked : box22008_0.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box22008_0_gram0)
    box22008_0_start_eq box22008_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
