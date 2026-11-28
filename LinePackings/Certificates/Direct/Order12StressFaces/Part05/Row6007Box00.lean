module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box6007_0_start : Option (Grid 12) := box6007_0_startRows.map Grid.ofRows
private theorem box6007_0_start_eq : (some (angleStart row6007Pattern row6007Cuts (203787883138514, 204157319045446))) = box6007_0_start := by decide +kernel

private def box6007_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_start.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4326140312130321043a8326121303210))).map Grid.toRows)
private def box6007_0_gram0_run0 : Option (Grid 12) := box6007_0_gram0_run0Rows.map Grid.ofRows
private theorem box6007_0_gram0_run0_eq : (box6007_0_start.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4326140312130321043a8326121303210)) = box6007_0_gram0_run0 := by decide +kernel

private def box6007_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run0.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4))).map Grid.toRows)
private def box6007_0_gram0_run8 : Option (Grid 12) := box6007_0_gram0_run8Rows.map Grid.ofRows
private theorem box6007_0_gram0_run8_eq : (box6007_0_gram0_run0.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4)) = box6007_0_gram0_run8 := by decide +kernel

private def box6007_0_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run8.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261))).map Grid.toRows)
private def box6007_0_gram0_run16 : Option (Grid 12) := box6007_0_gram0_run16Rows.map Grid.ofRows
private theorem box6007_0_gram0_run16_eq : (box6007_0_gram0_run8.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261)) = box6007_0_gram0_run16 := by decide +kernel

private def box6007_0_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run16.bind (run row6007Orientation.signs 8 0x5094905292614051213051205410321050745192549150417540213054105192509292613261213051203210906350925062))).map Grid.toRows)
private def box6007_0_gram0_run24 : Option (Grid 12) := box6007_0_gram0_run24Rows.map Grid.ofRows
private theorem box6007_0_gram0_run24_eq : (box6007_0_gram0_run16.bind (run row6007Orientation.signs 8 0x5094905292614051213051205410321050745192549150417540213054105192509292613261213051203210906350925062)) = box6007_0_gram0_run24 := by decide +kernel

private def box6007_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run24.bind (run row6007Orientation.signs 8 0x50949052926140512130512054103210507451925491504175402130541051925092))).map Grid.toRows)
private def box6007_0_gram0_run32 : Option (Grid 12) := box6007_0_gram0_run32Rows.map Grid.ofRows
private theorem box6007_0_gram0_run32_eq : (box6007_0_gram0_run24.bind (run row6007Orientation.signs 8 0x50949052926140512130512054103210507451925491504175402130541051925092)) = box6007_0_gram0_run32 := by decide +kernel

private def box6007_0_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run32.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074))).map Grid.toRows)
private def box6007_0_gram0_run40 : Option (Grid 12) := box6007_0_gram0_run40Rows.map Grid.ofRows
private theorem box6007_0_gram0_run40_eq : (box6007_0_gram0_run32.bind (run row6007Orientation.signs 8 0x509490529261405121305120541032105074)) = box6007_0_gram0_run40 := by decide +kernel

private def box6007_0_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_0_gram0_run40.bind (run row6007Orientation.signs 1 0x5094))).map Grid.toRows)
private def box6007_0_gram0_run48 : Option (Grid 12) := box6007_0_gram0_run48Rows.map Grid.ofRows
private theorem box6007_0_gram0_run48_eq : (box6007_0_gram0_run40.bind (run row6007Orientation.signs 1 0x5094)) = box6007_0_gram0_run48 := by decide +kernel

private theorem box6007_0_gram0_run : box6007_0_start.bind (run row6007Orientation.signs 49 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4326140312130321043a8326121303210) = box6007_0_gram0_run48 :=
  run_from_eq row6007Orientation.signs 8 41 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4326140312130321043a8326121303210 box6007_0_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 33 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4 box6007_0_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 25 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261 box6007_0_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 17 0x5094905292614051213051205410321050745192549150417540213054105192509292613261213051203210906350925062 box6007_0_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 9 0x50949052926140512130512054103210507451925491504175402130541051925092 box6007_0_gram0_run32_eq (run_from_eq row6007Orientation.signs 8 1 0x509490529261405121305120541032105074 box6007_0_gram0_run40_eq (box6007_0_gram0_run48_eq))))))

def box6007_0_gram0 : Tree 12 := .close 49 0x509490529261405121305120541032105074519254915041754021305410519250929261326121305120321090635092506260323261932121303210906360329261326193212130321032612130321051a4326140312130321043a8326121303210
private theorem box6007_0_gram0_checked : box6007_0_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_0_start = true :=
  Tree.checkToFrom_close_eq box6007_0_gram0_run (by decide +kernel)

def box6007_0 : CoherenceTree 12 := .box box6007_0_gram0

theorem box6007_0_checked : box6007_0.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box6007_0_gram0)
    box6007_0_start_eq box6007_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
