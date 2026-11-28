module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12415_0_start : Option (Grid 12) := box12415_0_startRows.map Grid.ofRows
private theorem box12415_0_start_eq : (some (angleStart row12415Pattern row12415Cuts (203787883138514, 204157319045446))) = box12415_0_start := by decide +kernel

private def box12415_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_0_start.bind (run row12415Orientation.signs 32 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a14031618061304310b4a9408686b4ba94638460848143403121304310b4a9408686b4ba94ba644031b4a9ba94ba643270b4a9ba94ba644381b4a9ba94ba64b4a961a4ba646372))).map Grid.toRows)
private def box12415_0_gram0_run0 : Option (Grid 12) := box12415_0_gram0_run0Rows.map Grid.ofRows
private theorem box12415_0_gram0_run0_eq : (box12415_0_start.bind (run row12415Orientation.signs 32 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a14031618061304310b4a9408686b4ba94638460848143403121304310b4a9408686b4ba94ba644031b4a9ba94ba643270b4a9ba94ba644381b4a9ba94ba64b4a961a4ba646372)) = box12415_0_gram0_run0 := by decide +kernel

private def box12415_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_0_gram0_run0.bind (run row12415Orientation.signs 32 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a1403161806130))).map Grid.toRows)
private def box12415_0_gram0_run32 : Option (Grid 12) := box12415_0_gram0_run32Rows.map Grid.ofRows
private theorem box12415_0_gram0_run32_eq : (box12415_0_gram0_run0.bind (run row12415Orientation.signs 32 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a1403161806130)) = box12415_0_gram0_run32 := by decide +kernel

private def box12415_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_0_gram0_run32.bind (run row12415Orientation.signs 4 0x876363a2a3726372))).map Grid.toRows)
private def box12415_0_gram0_run64 : Option (Grid 12) := box12415_0_gram0_run64Rows.map Grid.ofRows
private theorem box12415_0_gram0_run64_eq : (box12415_0_gram0_run32.bind (run row12415Orientation.signs 4 0x876363a2a3726372)) = box12415_0_gram0_run64 := by decide +kernel

private theorem box12415_0_gram0_run : box12415_0_start.bind (run row12415Orientation.signs 68 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a14031618061304310b4a9408686b4ba94638460848143403121304310b4a9408686b4ba94ba644031b4a9ba94ba643270b4a9ba94ba644381b4a9ba94ba64b4a961a4ba646372) = box12415_0_gram0_run64 :=
  run_from_eq row12415Orientation.signs 32 36 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a14031618061304310b4a9408686b4ba94638460848143403121304310b4a9408686b4ba94ba644031b4a9ba94ba643270b4a9ba94ba644381b4a9ba94ba64b4a961a4ba646372 box12415_0_gram0_run0_eq (run_from_eq row12415Orientation.signs 32 4 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a1403161806130 box12415_0_gram0_run32_eq (box12415_0_gram0_run64_eq))

def box12415_0_gram0 : Tree 12 := .close 68 0x876363a2a3726372a36276a1a2718761a26163402130431032104086217663b4b38480436372617276a1762161802130431032104086a276217686b48164814376a14031618061304310b4a9408686b4ba94638460848143403121304310b4a9408686b4ba94ba644031b4a9ba94ba643270b4a9ba94ba644381b4a9ba94ba64b4a961a4ba646372
private theorem box12415_0_gram0_checked : box12415_0_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_0_start = true :=
  Tree.checkToFrom_close_eq box12415_0_gram0_run (by decide +kernel)

def box12415_0 : CoherenceTree 12 := .box box12415_0_gram0

theorem box12415_0_checked : box12415_0.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12415_0_gram0)
    box12415_0_start_eq box12415_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
