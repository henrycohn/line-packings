module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box28252_2_start : Option (Grid 12) := box28252_2_startRows.map Grid.ofRows
private theorem box28252_2_start_eq : (some (angleStart row28252Pattern row28252Cuts (206743370393976, 207112806300908))) = box28252_2_start := by decide +kernel

private def box28252_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_2_start.bind (run row28252Orientation.signs 32 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a57194ba84b973605370625041a4809740765350437062a09154a7a1b5b7a5ba8475637653a480a098978465b375a36093b783b483b183814390438043a0919031))).map Grid.toRows)
private def box28252_2_gram0_run0 : Option (Grid 12) := box28252_2_gram0_run0Rows.map Grid.ofRows
private theorem box28252_2_gram0_run0_eq : (box28252_2_start.bind (run row28252Orientation.signs 32 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a57194ba84b973605370625041a4809740765350437062a09154a7a1b5b7a5ba8475637653a480a098978465b375a36093b783b483b183814390438043a0919031)) = box28252_2_gram0_run0 := by decide +kernel

private def box28252_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_2_gram0_run0.bind (run row28252Orientation.signs 29 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a5))).map Grid.toRows)
private def box28252_2_gram0_run32 : Option (Grid 12) := box28252_2_gram0_run32Rows.map Grid.ofRows
private theorem box28252_2_gram0_run32_eq : (box28252_2_gram0_run0.bind (run row28252Orientation.signs 29 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a5)) = box28252_2_gram0_run32 := by decide +kernel

private theorem box28252_2_gram0_run : box28252_2_start.bind (run row28252Orientation.signs 61 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a57194ba84b973605370625041a4809740765350437062a09154a7a1b5b7a5ba8475637653a480a098978465b375a36093b783b483b183814390438043a0919031) = box28252_2_gram0_run32 :=
  run_from_eq row28252Orientation.signs 32 29 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a57194ba84b973605370625041a4809740765350437062a09154a7a1b5b7a5ba8475637653a480a098978465b375a36093b783b483b183814390438043a0919031 box28252_2_gram0_run0_eq (box28252_2_gram0_run32_eq)

def box28252_2_gram0 : Tree 12 := .close 61 0x87a18741714070a8a1b5a17471937062a091ba81a08187417190a4809740b198a1b571a4a174b97360537062a09150419740b19854a7a1b5b7a57194ba84b973605370625041a4809740765350437062a09154a7a1b5b7a5ba8475637653a480a098978465b375a36093b783b483b183814390438043a0919031
private theorem box28252_2_gram0_checked : box28252_2_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_2_start = true :=
  Tree.checkToFrom_close_eq box28252_2_gram0_run (by decide +kernel)

def box28252_2 : CoherenceTree 12 := .box box28252_2_gram0

theorem box28252_2_checked : box28252_2.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box28252_2_gram0)
    box28252_2_start_eq box28252_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
