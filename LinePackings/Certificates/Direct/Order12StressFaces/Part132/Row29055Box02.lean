module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29055 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29055_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29055Pattern row29055Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box29055_2_start : Option (Grid 12) := box29055_2_startRows.map Grid.ofRows
private theorem box29055_2_start_eq : (some (angleStart row29055Pattern row29055Cuts (206004498580110, 206743370393976))) = box29055_2_start := by decide +kernel

private def box29055_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_2_start.bind (run row29055Orientation.signs 32 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821b790b490719021909740734075bab584b0848793849370828091548192819821b7902190b194b0848793b0938563904392815471853121709740734071407130))).map Grid.toRows)
private def box29055_2_gram0_run0 : Option (Grid 12) := box29055_2_gram0_run0Rows.map Grid.ofRows
private theorem box29055_2_gram0_run0_eq : (box29055_2_start.bind (run row29055Orientation.signs 32 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821b790b490719021909740734075bab584b0848793849370828091548192819821b7902190b194b0848793b0938563904392815471853121709740734071407130)) = box29055_2_gram0_run0 := by decide +kernel

private def box29055_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_2_gram0_run0.bind (run row29055Orientation.signs 32 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821))).map Grid.toRows)
private def box29055_2_gram0_run32 : Option (Grid 12) := box29055_2_gram0_run32Rows.map Grid.ofRows
private theorem box29055_2_gram0_run32_eq : (box29055_2_gram0_run0.bind (run row29055Orientation.signs 32 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821)) = box29055_2_gram0_run32 := by decide +kernel

private def box29055_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_2_gram0_run32.bind (run row29055Orientation.signs 13 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790))).map Grid.toRows)
private def box29055_2_gram0_run64 : Option (Grid 12) := box29055_2_gram0_run64Rows.map Grid.ofRows
private theorem box29055_2_gram0_run64_eq : (box29055_2_gram0_run32.bind (run row29055Orientation.signs 13 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790)) = box29055_2_gram0_run64 := by decide +kernel

private theorem box29055_2_gram0_run : box29055_2_start.bind (run row29055Orientation.signs 77 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821b790b490719021909740734075bab584b0848793849370828091548192819821b7902190b194b0848793b0938563904392815471853121709740734071407130) = box29055_2_gram0_run64 :=
  run_from_eq row29055Orientation.signs 32 45 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821b790b490719021909740734075bab584b0848793849370828091548192819821b7902190b194b0848793b0938563904392815471853121709740734071407130 box29055_2_gram0_run0_eq (run_from_eq row29055Orientation.signs 32 13 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821 box29055_2_gram0_run32_eq (box29055_2_gram0_run64_eq))

def box29055_2_gram0 : Tree 12 := .close 77 0x753175ba71baa1b7b5a7b7a5b1a5b584b1847354849398b1b790b490719054709740754075bab1a5a17585b4b584b08450747082b0915481b790b4909740714075bab1a5a17585b4b584b184b084879384937082809154819821b790b490719021909740734075bab584b0848793849370828091548192819821b7902190b194b0848793b0938563904392815471853121709740734071407130
private theorem box29055_2_gram0_checked : box29055_2_gram0.checkToFrom row29055Orientation.signs (fun _ => false) box29055_2_start = true :=
  Tree.checkToFrom_close_eq box29055_2_gram0_run (by decide +kernel)

def box29055_2 : CoherenceTree 12 := .box box29055_2_gram0

theorem box29055_2_checked : box29055_2.withAngles row29055Pattern row29055Orientation.signs row29055Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29055Pattern) (s := row29055Orientation.signs) (cuts := row29055Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box29055_2_gram0)
    box29055_2_start_eq box29055_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
