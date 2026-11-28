module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram47_right.bind (run row27679Orientation.signs 26 0x714343817341813071438043734140314381813071438043403143818130804340314381813080434031438173418130b3848043))).map Grid.toRows)
private def box27679_15_gram195_run0 : Option (Grid 12) := box27679_15_gram195_run0Rows.map Grid.ofRows
private theorem box27679_15_gram195_run0_eq : (box27679_15_gram47_right.bind (run row27679Orientation.signs 26 0x714343817341813071438043734140314381813071438043403143818130804340314381813080434031438173418130b3848043)) = box27679_15_gram195_run0 := by decide +kernel

private theorem box27679_15_gram195_run : box27679_15_gram47_right.bind (run row27679Orientation.signs 26 0x714343817341813071438043734140314381813071438043403143818130804340314381813080434031438173418130b3848043) = box27679_15_gram195_run0 :=
  box27679_15_gram195_run0_eq

private def box27679_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram195_run0 0 0 1 7 (-110676624094665) false).map Grid.toRows)
private def box27679_15_gram195_left : Option (Grid 12) := box27679_15_gram195_leftRows.map Grid.ofRows
private theorem box27679_15_gram195_left_eq : splitChild? row27679Orientation.signs box27679_15_gram195_run0 0 0 1 7 (-110676624094665) false = box27679_15_gram195_left := by decide +kernel

private def box27679_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram195_run0 0 0 1 7 (-110676624094665) true).map Grid.toRows)
private def box27679_15_gram195_right : Option (Grid 12) := box27679_15_gram195_rightRows.map Grid.ofRows
private theorem box27679_15_gram195_right_eq : splitChild? row27679Orientation.signs box27679_15_gram195_run0 0 0 1 7 (-110676624094665) true = box27679_15_gram195_right := by decide +kernel

private def box27679_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram195_left.bind (run row27679Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27679_15_gram196_run0 : Option (Grid 12) := box27679_15_gram196_run0Rows.map Grid.ofRows
private theorem box27679_15_gram196_run0_eq : (box27679_15_gram195_left.bind (run row27679Orientation.signs 3 0x714343717341)) = box27679_15_gram196_run0 := by decide +kernel

private theorem box27679_15_gram196_run : box27679_15_gram195_left.bind (run row27679Orientation.signs 3 0x714343717341) = box27679_15_gram196_run0 :=
  box27679_15_gram196_run0_eq

def box27679_15_gram196 : Tree 12 := .close 3 0x714343717341
private theorem box27679_15_gram196_checked : box27679_15_gram196.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram195_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram196_run (by decide +kernel)

private def box27679_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram195_right.bind (run row27679Orientation.signs 12 0xb084b490b083804390314031847391739743914343717341))).map Grid.toRows)
private def box27679_15_gram197_run0 : Option (Grid 12) := box27679_15_gram197_run0Rows.map Grid.ofRows
private theorem box27679_15_gram197_run0_eq : (box27679_15_gram195_right.bind (run row27679Orientation.signs 12 0xb084b490b083804390314031847391739743914343717341)) = box27679_15_gram197_run0 := by decide +kernel

private theorem box27679_15_gram197_run : box27679_15_gram195_right.bind (run row27679Orientation.signs 12 0xb084b490b083804390314031847391739743914343717341) = box27679_15_gram197_run0 :=
  box27679_15_gram197_run0_eq

private def box27679_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram197_run0 0 0 1 7 (-103240191460661) false).map Grid.toRows)
private def box27679_15_gram197_left : Option (Grid 12) := box27679_15_gram197_leftRows.map Grid.ofRows
private theorem box27679_15_gram197_left_eq : splitChild? row27679Orientation.signs box27679_15_gram197_run0 0 0 1 7 (-103240191460661) false = box27679_15_gram197_left := by decide +kernel

private def box27679_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram197_run0 0 0 1 7 (-103240191460661) true).map Grid.toRows)
private def box27679_15_gram197_right : Option (Grid 12) := box27679_15_gram197_rightRows.map Grid.ofRows
private theorem box27679_15_gram197_right_eq : splitChild? row27679Orientation.signs box27679_15_gram197_run0 0 0 1 7 (-103240191460661) true = box27679_15_gram197_right := by decide +kernel

private def box27679_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram197_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_15_gram198_run0 : Option (Grid 12) := box27679_15_gram198_run0Rows.map Grid.ofRows
private theorem box27679_15_gram198_run0_eq : (box27679_15_gram197_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_15_gram198_run0 := by decide +kernel

private theorem box27679_15_gram198_run : box27679_15_gram197_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_15_gram198_run0 :=
  box27679_15_gram198_run0_eq

def box27679_15_gram198 : Tree 12 := .close 1 0x4173
private theorem box27679_15_gram198_checked : box27679_15_gram198.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram198_run (by decide +kernel)

private def box27679_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram197_right.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571b790b4903270813075ba6397b184b084b7939043804370437632b571973170314031b4903270b184b084b193b78384739173974391439043437173417031b490))).map Grid.toRows)
private def box27679_15_gram199_run0 : Option (Grid 12) := box27679_15_gram199_run0Rows.map Grid.ofRows
private theorem box27679_15_gram199_run0_eq : (box27679_15_gram197_right.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571b790b4903270813075ba6397b184b084b7939043804370437632b571973170314031b4903270b184b084b193b78384739173974391439043437173417031b490)) = box27679_15_gram199_run0 := by decide +kernel

private def box27679_15_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram199_run0.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571))).map Grid.toRows)
private def box27679_15_gram199_run32 : Option (Grid 12) := box27679_15_gram199_run32Rows.map Grid.ofRows
private theorem box27679_15_gram199_run32_eq : (box27679_15_gram199_run0.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571)) = box27679_15_gram199_run32 := by decide +kernel

private def box27679_15_gram199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram199_run32.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b571))).map Grid.toRows)
private def box27679_15_gram199_run64 : Option (Grid 12) := box27679_15_gram199_run64Rows.map Grid.ofRows
private theorem box27679_15_gram199_run64_eq : (box27679_15_gram199_run32.bind (run row27679Orientation.signs 32 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b571)) = box27679_15_gram199_run64 := by decide +kernel

private def box27679_15_gram199_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram199_run64.bind (run row27679Orientation.signs 5 0x73525371734175ba71ba))).map Grid.toRows)
private def box27679_15_gram199_run96 : Option (Grid 12) := box27679_15_gram199_run96Rows.map Grid.ofRows
private theorem box27679_15_gram199_run96_eq : (box27679_15_gram199_run64.bind (run row27679Orientation.signs 5 0x73525371734175ba71ba)) = box27679_15_gram199_run96 := by decide +kernel

private theorem box27679_15_gram199_run : box27679_15_gram197_right.bind (run row27679Orientation.signs 101 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571b790b4903270813075ba6397b184b084b7939043804370437632b571973170314031b4903270b184b084b193b78384739173974391439043437173417031b490) = box27679_15_gram199_run96 :=
  run_from_eq row27679Orientation.signs 32 69 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571b790b4903270813075ba6397b184b084b7939043804370437632b571973170314031b4903270b184b084b193b78384739173974391439043437173417031b490 box27679_15_gram199_run0_eq (run_from_eq row27679Orientation.signs 32 37 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571 box27679_15_gram199_run32_eq (run_from_eq row27679Orientation.signs 32 5 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b571 box27679_15_gram199_run64_eq (box27679_15_gram199_run96_eq)))

def box27679_15_gram199 : Tree 12 := .close 101 0x73525371734175ba71ba5296a175b584547352737532b781957185715471537175ba5296b584b18452737532b7819571857154715371b49075bab5a75296b184b08452737532b781b5719571b49075bab5a775965296b184b08452737632b781b57195715371b49075ba63977596b184b0847632b781b5719571b49075ba6397b184b08492737632b571b790b4903270813075ba6397b184b084b7939043804370437632b571973170314031b4903270b184b084b193b78384739173974391439043437173417031b490
private theorem box27679_15_gram199_checked : box27679_15_gram199.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram199_run (by decide +kernel)

def box27679_15_gram197 : Tree 12 := .split 12 0xb084b490b083804390314031847391739743914343717341 1 7 (-103240191460661) box27679_15_gram198 box27679_15_gram199
private theorem box27679_15_gram197_checked : box27679_15_gram197.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram197_run box27679_15_gram197_left_eq box27679_15_gram197_right_eq box27679_15_gram198_checked box27679_15_gram199_checked

def box27679_15_gram195 : Tree 12 := .split 26 0x714343817341813071438043734140314381813071438043403143818130804340314381813080434031438173418130b3848043 1 7 (-110676624094665) box27679_15_gram196 box27679_15_gram197
theorem box27679_15_gram195_checked : box27679_15_gram195.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram195_run box27679_15_gram195_left_eq box27679_15_gram195_right_eq box27679_15_gram196_checked box27679_15_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
