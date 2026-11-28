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
private def box27679_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram85_left.bind (run row27679Orientation.signs 5 0x90438043754154314031))).map Grid.toRows)
private def box27679_15_gram86_run0 : Option (Grid 12) := box27679_15_gram86_run0Rows.map Grid.ofRows
private theorem box27679_15_gram86_run0_eq : (box27679_15_gram85_left.bind (run row27679Orientation.signs 5 0x90438043754154314031)) = box27679_15_gram86_run0 := by decide +kernel

private theorem box27679_15_gram86_run : box27679_15_gram85_left.bind (run row27679Orientation.signs 5 0x90438043754154314031) = box27679_15_gram86_run0 :=
  box27679_15_gram86_run0_eq

private def box27679_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram86_run0 0 0 1 7 (-120526528904053) false).map Grid.toRows)
private def box27679_15_gram86_left : Option (Grid 12) := box27679_15_gram86_leftRows.map Grid.ofRows
private theorem box27679_15_gram86_left_eq : splitChild? row27679Orientation.signs box27679_15_gram86_run0 0 0 1 7 (-120526528904053) false = box27679_15_gram86_left := by decide +kernel

private def box27679_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram86_run0 0 0 1 7 (-120526528904053) true).map Grid.toRows)
private def box27679_15_gram86_right : Option (Grid 12) := box27679_15_gram86_rightRows.map Grid.ofRows
private theorem box27679_15_gram86_right_eq : splitChild? row27679Orientation.signs box27679_15_gram86_run0 0 0 1 7 (-120526528904053) true = box27679_15_gram86_right := by decide +kernel

private def box27679_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram86_left.bind (run row27679Orientation.signs 32 0xa4715471b5a7a375a175a354a05475baa475b543547153715041b790b490974075baa397b083a9738073b54354717031b790b4909740a387b083734170417531))).map Grid.toRows)
private def box27679_15_gram87_run0 : Option (Grid 12) := box27679_15_gram87_run0Rows.map Grid.ofRows
private theorem box27679_15_gram87_run0_eq : (box27679_15_gram86_left.bind (run row27679Orientation.signs 32 0xa4715471b5a7a375a175a354a05475baa475b543547153715041b790b490974075baa397b083a9738073b54354717031b790b4909740a387b083734170417531)) = box27679_15_gram87_run0 := by decide +kernel

private theorem box27679_15_gram87_run : box27679_15_gram86_left.bind (run row27679Orientation.signs 32 0xa4715471b5a7a375a175a354a05475baa475b543547153715041b790b490974075baa397b083a9738073b54354717031b790b4909740a387b083734170417531) = box27679_15_gram87_run0 :=
  box27679_15_gram87_run0_eq

private def box27679_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram87_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
private def box27679_15_gram87_left : Option (Grid 12) := box27679_15_gram87_leftRows.map Grid.ofRows
private theorem box27679_15_gram87_left_eq : splitChild? row27679Orientation.signs box27679_15_gram87_run0 0 0 3 4 (149716616330681) false = box27679_15_gram87_left := by decide +kernel

private def box27679_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram87_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
private def box27679_15_gram87_right : Option (Grid 12) := box27679_15_gram87_rightRows.map Grid.ofRows
private theorem box27679_15_gram87_right_eq : splitChild? row27679Orientation.signs box27679_15_gram87_run0 0 0 3 4 (149716616330681) true = box27679_15_gram87_right := by decide +kernel

private def box27679_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram87_left.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7b0a7b7a5a175a054b543a971a4715471a9b0a4b0b790b490974075bab5a7b7a5a175a054b193b083a473a0738073b54391439043804375417341704154314031))).map Grid.toRows)
private def box27679_15_gram88_run0 : Option (Grid 12) := box27679_15_gram88_run0Rows.map Grid.ofRows
private theorem box27679_15_gram88_run0_eq : (box27679_15_gram87_left.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7b0a7b7a5a175a054b543a971a4715471a9b0a4b0b790b490974075bab5a7b7a5a175a054b193b083a473a0738073b54391439043804375417341704154314031)) = box27679_15_gram88_run0 := by decide +kernel

private def box27679_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram88_run0.bind (run row27679Orientation.signs 20 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7))).map Grid.toRows)
private def box27679_15_gram88_run32 : Option (Grid 12) := box27679_15_gram88_run32Rows.map Grid.ofRows
private theorem box27679_15_gram88_run32_eq : (box27679_15_gram88_run0.bind (run row27679Orientation.signs 20 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7)) = box27679_15_gram88_run32 := by decide +kernel

private theorem box27679_15_gram88_run : box27679_15_gram87_left.bind (run row27679Orientation.signs 52 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7b0a7b7a5a175a054b543a971a4715471a9b0a4b0b790b490974075bab5a7b7a5a175a054b193b083a473a0738073b54391439043804375417341704154314031) = box27679_15_gram88_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7b0a7b7a5a175a054b543a971a4715471a9b0a4b0b790b490974075bab5a7b7a5a175a054b193b083a473a0738073b54391439043804375417341704154314031 box27679_15_gram88_run0_eq (box27679_15_gram88_run32_eq)

def box27679_15_gram88 : Tree 12 := .close 52 0xa0b9b097b7a5b5a4b0a4a054b083b543a47154717051b341a4b0b790b490a19075baa0b9b5a7b1a7b0a7b7a5a175a054b543a971a4715471a9b0a4b0b790b490974075bab5a7b7a5a175a054b193b083a473a0738073b54391439043804375417341704154314031
private theorem box27679_15_gram88_checked : box27679_15_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram88_run (by decide +kernel)

private def box27679_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram87_right.bind (run row27679Orientation.signs 32 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b54075baa0b9b5a7a175b084a054b083b543a9719571a4715471a9b0b790b490974075bab384b084a054a4738473a173a0738073b543914390438043734170414031))).map Grid.toRows)
private def box27679_15_gram89_run0 : Option (Grid 12) := box27679_15_gram89_run0Rows.map Grid.ofRows
private theorem box27679_15_gram89_run0_eq : (box27679_15_gram87_right.bind (run row27679Orientation.signs 32 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b54075baa0b9b5a7a175b084a054b083b543a9719571a4715471a9b0b790b490974075bab384b084a054a4738473a173a0738073b543914390438043734170414031)) = box27679_15_gram89_run0 := by decide +kernel

private def box27679_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram89_run0.bind (run row27679Orientation.signs 24 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b540))).map Grid.toRows)
private def box27679_15_gram89_run32 : Option (Grid 12) := box27679_15_gram89_run32Rows.map Grid.ofRows
private theorem box27679_15_gram89_run32_eq : (box27679_15_gram89_run0.bind (run row27679Orientation.signs 24 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b540)) = box27679_15_gram89_run32 := by decide +kernel

private theorem box27679_15_gram89_run : box27679_15_gram87_right.bind (run row27679Orientation.signs 56 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b54075baa0b9b5a7a175b084a054b083b543a9719571a4715471a9b0b790b490974075bab384b084a054a4738473a173a0738073b543914390438043734170414031) = box27679_15_gram89_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b54075baa0b9b5a7a175b084a054b083b543a9719571a4715471a9b0b790b490974075bab384b084a054a4738473a173a0738073b543914390438043734170414031 box27679_15_gram89_run0_eq (box27679_15_gram89_run32_eq)

def box27679_15_gram89 : Tree 12 := .close 56 0xb0a4b084a054a4715471a4b0b490a19075baa0b9b0a9a975a175b084b054a054a4715471a9b0a4b0b790b490a190b54075baa0b9b5a7a175b084a054b083b543a9719571a4715471a9b0b790b490974075bab384b084a054a4738473a173a0738073b543914390438043734170414031
private theorem box27679_15_gram89_checked : box27679_15_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram89_run (by decide +kernel)

def box27679_15_gram87 : Tree 12 := .split 32 0xa4715471b5a7a375a175a354a05475baa475b543547153715041b790b490974075baa397b083a9738073b54354717031b790b4909740a387b083734170417531 3 4 (149716616330681) box27679_15_gram88 box27679_15_gram89
private theorem box27679_15_gram87_checked : box27679_15_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram87_run box27679_15_gram87_left_eq box27679_15_gram87_right_eq box27679_15_gram88_checked box27679_15_gram89_checked

private theorem box27679_15_gram90_run : box27679_15_gram86_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram86_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram86_right

private def box27679_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram86_right 0 0 3 4 (149716616330681) false).map Grid.toRows)
private def box27679_15_gram90_left : Option (Grid 12) := box27679_15_gram90_leftRows.map Grid.ofRows
private theorem box27679_15_gram90_left_eq : splitChild? row27679Orientation.signs box27679_15_gram86_right 0 0 3 4 (149716616330681) false = box27679_15_gram90_left := by decide +kernel

private def box27679_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram86_right 0 0 3 4 (149716616330681) true).map Grid.toRows)
private def box27679_15_gram90_right : Option (Grid 12) := box27679_15_gram90_rightRows.map Grid.ofRows
private theorem box27679_15_gram90_right_eq : splitChild? row27679Orientation.signs box27679_15_gram86_right 0 0 3 4 (149716616330681) true = box27679_15_gram90_right := by decide +kernel

private def box27679_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram90_left.bind (run row27679Orientation.signs 32 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b543547153415041a821a3212130321075baa175b5435471b790213075baa397b543547182719741b790b4909740b08384738073914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_15_gram91_run0 : Option (Grid 12) := box27679_15_gram91_run0Rows.map Grid.ofRows
private theorem box27679_15_gram91_run0_eq : (box27679_15_gram90_left.bind (run row27679Orientation.signs 32 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b543547153415041a821a3212130321075baa175b5435471b790213075baa397b543547182719741b790b4909740b08384738073914390438043327175417341704154314031)) = box27679_15_gram91_run0 := by decide +kernel

private def box27679_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram91_run0.bind (run row27679Orientation.signs 17 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b54354715341))).map Grid.toRows)
private def box27679_15_gram91_run32 : Option (Grid 12) := box27679_15_gram91_run32Rows.map Grid.ofRows
private theorem box27679_15_gram91_run32_eq : (box27679_15_gram91_run0.bind (run row27679Orientation.signs 17 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b54354715341)) = box27679_15_gram91_run32 := by decide +kernel

private theorem box27679_15_gram91_run : box27679_15_gram90_left.bind (run row27679Orientation.signs 49 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b543547153415041a821a3212130321075baa175b5435471b790213075baa397b543547182719741b790b4909740b08384738073914390438043327175417341704154314031) = box27679_15_gram91_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b543547153415041a821a3212130321075baa175b5435471b790213075baa397b543547182719741b790b4909740b08384738073914390438043327175417341704154314031 box27679_15_gram91_run0_eq (box27679_15_gram91_run32_eq)

private def box27679_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram91_run32 0 0 1 7 (-116406067224487) false).map Grid.toRows)
private def box27679_15_gram91_left : Option (Grid 12) := box27679_15_gram91_leftRows.map Grid.ofRows
private theorem box27679_15_gram91_left_eq : splitChild? row27679Orientation.signs box27679_15_gram91_run32 0 0 1 7 (-116406067224487) false = box27679_15_gram91_left := by decide +kernel

private def box27679_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram91_run32 0 0 1 7 (-116406067224487) true).map Grid.toRows)
private def box27679_15_gram91_right : Option (Grid 12) := box27679_15_gram91_rightRows.map Grid.ofRows
private theorem box27679_15_gram91_right_eq : splitChild? row27679Orientation.signs box27679_15_gram91_run32 0 0 1 7 (-116406067224487) true = box27679_15_gram91_right := by decide +kernel

private def box27679_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram91_left.bind (run row27679Orientation.signs 32 0xa95090baa0b9b0a9a0b4b084a054b083a073a9719571a4715471a9b0a4b0b4908430b3a7a387a375a175b084a054a4738473a173a0738073a971a4719741754173417041))).map Grid.toRows)
private def box27679_15_gram92_run0 : Option (Grid 12) := box27679_15_gram92_run0Rows.map Grid.ofRows
private theorem box27679_15_gram92_run0_eq : (box27679_15_gram91_left.bind (run row27679Orientation.signs 32 0xa95090baa0b9b0a9a0b4b084a054b083a073a9719571a4715471a9b0a4b0b4908430b3a7a387a375a175b084a054a4738473a173a0738073a971a4719741754173417041)) = box27679_15_gram92_run0 := by decide +kernel

private def box27679_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram92_run0.bind (run row27679Orientation.signs 2 0xa95090ba))).map Grid.toRows)
private def box27679_15_gram92_run32 : Option (Grid 12) := box27679_15_gram92_run32Rows.map Grid.ofRows
private theorem box27679_15_gram92_run32_eq : (box27679_15_gram92_run0.bind (run row27679Orientation.signs 2 0xa95090ba)) = box27679_15_gram92_run32 := by decide +kernel

private theorem box27679_15_gram92_run : box27679_15_gram91_left.bind (run row27679Orientation.signs 34 0xa95090baa0b9b0a9a0b4b084a054b083a073a9719571a4715471a9b0a4b0b4908430b3a7a387a375a175b084a054a4738473a173a0738073a971a4719741754173417041) = box27679_15_gram92_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa95090baa0b9b0a9a0b4b084a054b083a073a9719571a4715471a9b0a4b0b4908430b3a7a387a375a175b084a054a4738473a173a0738073a971a4719741754173417041 box27679_15_gram92_run0_eq (box27679_15_gram92_run32_eq)

def box27679_15_gram92 : Tree 12 := .close 34 0xa95090baa0b9b0a9a0b4b084a054b083a073a9719571a4715471a9b0a4b0b4908430b3a7a387a375a175b084a054a4738473a173a0738073a971a4719741754173417041
private theorem box27679_15_gram92_checked : box27679_15_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram92_run (by decide +kernel)

private def box27679_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram91_right.bind (run row27679Orientation.signs 32 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9a095a175b08475a3a073a97195715341a9b0b790b490b540843075baa387a375a175b084a854a054a4738473a173a0738073b543a971a4715471974173417041))).map Grid.toRows)
private def box27679_15_gram93_run0 : Option (Grid 12) := box27679_15_gram93_run0Rows.map Grid.ofRows
private theorem box27679_15_gram93_run0_eq : (box27679_15_gram91_right.bind (run row27679Orientation.signs 32 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9a095a175b08475a3a073a97195715341a9b0b790b490b540843075baa387a375a175b084a854a054a4738473a173a0738073b543a971a4715471974173417041)) = box27679_15_gram93_run0 := by decide +kernel

private def box27679_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram93_run0.bind (run row27679Orientation.signs 14 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9))).map Grid.toRows)
private def box27679_15_gram93_run32 : Option (Grid 12) := box27679_15_gram93_run32Rows.map Grid.ofRows
private theorem box27679_15_gram93_run32_eq : (box27679_15_gram93_run0.bind (run row27679Orientation.signs 14 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9)) = box27679_15_gram93_run32 := by decide +kernel

private theorem box27679_15_gram93_run : box27679_15_gram91_right.bind (run row27679Orientation.signs 46 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9a095a175b08475a3a073a97195715341a9b0b790b490b540843075baa387a375a175b084a854a054a4738473a173a0738073b543a971a4715471974173417041) = box27679_15_gram93_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9a095a175b08475a3a073a97195715341a9b0b790b490b540843075baa387a375a175b084a854a054a4738473a173a0738073b543a971a4715471974173417041 box27679_15_gram93_run0_eq (box27679_15_gram93_run32_eq)

def box27679_15_gram93 : Tree 12 := .close 46 0x90baa0b9b0a9b084a054a971a4715471a9b0a4b0b490a19075baa0b9a095a175b08475a3a073a97195715341a9b0b790b490b540843075baa387a375a175b084a854a054a4738473a173a0738073b543a971a4715471974173417041
private theorem box27679_15_gram93_checked : box27679_15_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram93_run (by decide +kernel)

def box27679_15_gram91 : Tree 12 := .split 49 0x85a7a387a854a054a473a4715031a173534175ba85a7a387a375a175b543547153415041a821a3212130321075baa175b5435471b790213075baa397b543547182719741b790b4909740b08384738073914390438043327175417341704154314031 1 7 (-116406067224487) box27679_15_gram92 box27679_15_gram93
private theorem box27679_15_gram91_checked : box27679_15_gram91.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram91_run box27679_15_gram91_left_eq box27679_15_gram91_right_eq box27679_15_gram92_checked box27679_15_gram93_checked

private def box27679_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram90_right.bind (run row27679Orientation.signs 24 0xa354a471547175baa175b543547175bab54350435471b790b490a397b0839740b3848073914390438043734170414031))).map Grid.toRows)
private def box27679_15_gram94_run0 : Option (Grid 12) := box27679_15_gram94_run0Rows.map Grid.ofRows
private theorem box27679_15_gram94_run0_eq : (box27679_15_gram90_right.bind (run row27679Orientation.signs 24 0xa354a471547175baa175b543547175bab54350435471b790b490a397b0839740b3848073914390438043734170414031)) = box27679_15_gram94_run0 := by decide +kernel

private theorem box27679_15_gram94_run : box27679_15_gram90_right.bind (run row27679Orientation.signs 24 0xa354a471547175baa175b543547175bab54350435471b790b490a397b0839740b3848073914390438043734170414031) = box27679_15_gram94_run0 :=
  box27679_15_gram94_run0_eq

private def box27679_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram94_run0 0 0 1 7 (-116406067224487) false).map Grid.toRows)
private def box27679_15_gram94_left : Option (Grid 12) := box27679_15_gram94_leftRows.map Grid.ofRows
private theorem box27679_15_gram94_left_eq : splitChild? row27679Orientation.signs box27679_15_gram94_run0 0 0 1 7 (-116406067224487) false = box27679_15_gram94_left := by decide +kernel

private def box27679_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram94_run0 0 0 1 7 (-116406067224487) true).map Grid.toRows)
private def box27679_15_gram94_right : Option (Grid 12) := box27679_15_gram94_rightRows.map Grid.ofRows
private theorem box27679_15_gram94_right_eq : splitChild? row27679Orientation.signs box27679_15_gram94_run0 0 0 1 7 (-116406067224487) true = box27679_15_gram94_right := by decide +kernel

private def box27679_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram94_left.bind (run row27679Orientation.signs 32 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0b790b490a470b54075baa0b9b5a7a175b084a054a073a971a47154715041b790b49075baa387a375a175b084a05484738073b543547153719741754173417041))).map Grid.toRows)
private def box27679_15_gram95_run0 : Option (Grid 12) := box27679_15_gram95_run0Rows.map Grid.ofRows
private theorem box27679_15_gram95_run0_eq : (box27679_15_gram94_left.bind (run row27679Orientation.signs 32 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0b790b490a470b54075baa0b9b5a7a175b084a054a073a971a47154715041b790b49075baa387a375a175b084a05484738073b543547153719741754173417041)) = box27679_15_gram95_run0 := by decide +kernel

private def box27679_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram95_run0.bind (run row27679Orientation.signs 32 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0))).map Grid.toRows)
private def box27679_15_gram95_run32 : Option (Grid 12) := box27679_15_gram95_run32Rows.map Grid.ofRows
private theorem box27679_15_gram95_run32_eq : (box27679_15_gram95_run0.bind (run row27679Orientation.signs 32 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0)) = box27679_15_gram95_run32 := by decide +kernel

private def box27679_15_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram95_run32.bind (run row27679Orientation.signs 2 0xa387a375))).map Grid.toRows)
private def box27679_15_gram95_run64 : Option (Grid 12) := box27679_15_gram95_run64Rows.map Grid.ofRows
private theorem box27679_15_gram95_run64_eq : (box27679_15_gram95_run32.bind (run row27679Orientation.signs 2 0xa387a375)) = box27679_15_gram95_run64 := by decide +kernel

private theorem box27679_15_gram95_run : box27679_15_gram94_left.bind (run row27679Orientation.signs 66 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0b790b490a470b54075baa0b9b5a7a175b084a054a073a971a47154715041b790b49075baa387a375a175b084a05484738073b543547153719741754173417041) = box27679_15_gram95_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0b790b490a470b54075baa0b9b5a7a175b084a054a073a971a47154715041b790b49075baa387a375a175b084a05484738073b543547153719741754173417041 box27679_15_gram95_run0_eq (run_from_eq row27679Orientation.signs 32 2 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0 box27679_15_gram95_run32_eq (box27679_15_gram95_run64_eq))

def box27679_15_gram95 : Tree 12 := .close 66 0xa387a375a8b4a4715371b490a19075baa0b9b0a9a175b084a054a971a4715471a9b0a4b0b790b490a190b54075baa0b9a175b084b054a0545043a971a47154715371a9b0b790b490a470b54075baa0b9b5a7a175b084a054a073a971a47154715041b790b49075baa387a375a175b084a05484738073b543547153719741754173417041
private theorem box27679_15_gram95_checked : box27679_15_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram95_run (by decide +kernel)

private def box27679_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram94_right.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073b543a971a47154715341b790b490854075baa387a095a175b084a854b543a9719571a4715471b490854075ba5041b790a175b08484738073b543974173417041))).map Grid.toRows)
private def box27679_15_gram96_run0 : Option (Grid 12) := box27679_15_gram96_run0Rows.map Grid.ofRows
private theorem box27679_15_gram96_run0_eq : (box27679_15_gram94_right.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073b543a971a47154715341b790b490854075baa387a095a175b084a854b543a9719571a4715471b490854075ba5041b790a175b08484738073b543974173417041)) = box27679_15_gram96_run0 := by decide +kernel

private def box27679_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram96_run0.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073))).map Grid.toRows)
private def box27679_15_gram96_run32 : Option (Grid 12) := box27679_15_gram96_run32Rows.map Grid.ofRows
private theorem box27679_15_gram96_run32_eq : (box27679_15_gram96_run0.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073)) = box27679_15_gram96_run32 := by decide +kernel

private def box27679_15_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram96_run32.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a4715471))).map Grid.toRows)
private def box27679_15_gram96_run64 : Option (Grid 12) := box27679_15_gram96_run64Rows.map Grid.ofRows
private theorem box27679_15_gram96_run64_eq : (box27679_15_gram96_run32.bind (run row27679Orientation.signs 32 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a4715471)) = box27679_15_gram96_run64 := by decide +kernel

private def box27679_15_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram96_run64.bind (run row27679Orientation.signs 7 0x75baa387a095a375a175b084a854))).map Grid.toRows)
private def box27679_15_gram96_run96 : Option (Grid 12) := box27679_15_gram96_run96Rows.map Grid.ofRows
private theorem box27679_15_gram96_run96_eq : (box27679_15_gram96_run64.bind (run row27679Orientation.signs 7 0x75baa387a095a375a175b084a854)) = box27679_15_gram96_run96 := by decide +kernel

private theorem box27679_15_gram96_run : box27679_15_gram94_right.bind (run row27679Orientation.signs 103 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073b543a971a47154715341b790b490854075baa387a095a175b084a854b543a9719571a4715471b490854075ba5041b790a175b08484738073b543974173417041) = box27679_15_gram96_run96 :=
  run_from_eq row27679Orientation.signs 32 71 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073b543a971a47154715341b790b490854075baa387a095a175b084a854b543a9719571a4715471b490854075ba5041b790a175b08484738073b543974173417041 box27679_15_gram96_run0_eq (run_from_eq row27679Orientation.signs 32 39 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073 box27679_15_gram96_run32_eq (run_from_eq row27679Orientation.signs 32 7 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a4715471 box27679_15_gram96_run64_eq (box27679_15_gram96_run96_eq)))

private def box27679_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram96_run96 0 0 3 4 (152039129734720) false).map Grid.toRows)
private def box27679_15_gram96_left : Option (Grid 12) := box27679_15_gram96_leftRows.map Grid.ofRows
private theorem box27679_15_gram96_left_eq : splitChild? row27679Orientation.signs box27679_15_gram96_run96 0 0 3 4 (152039129734720) false = box27679_15_gram96_left := by decide +kernel

private def box27679_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram96_run96 0 0 3 4 (152039129734720) true).map Grid.toRows)
private def box27679_15_gram96_right : Option (Grid 12) := box27679_15_gram96_rightRows.map Grid.ofRows
private theorem box27679_15_gram96_right_eq : splitChild? row27679Orientation.signs box27679_15_gram96_run96 0 0 3 4 (152039129734720) true = box27679_15_gram96_right := by decide +kernel

private def box27679_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram96_left.bind (run row27679Orientation.signs 32 0xa95090ba50baa0b9b5a9b0a9a097a095b084a97195719741a9b0b490b540843075baa095a175b084b0838473a173a0738073b543914390438043a97195715471754173417041504154314031a9b0b490))).map Grid.toRows)
private def box27679_15_gram97_run0 : Option (Grid 12) := box27679_15_gram97_run0Rows.map Grid.ofRows
private theorem box27679_15_gram97_run0_eq : (box27679_15_gram96_left.bind (run row27679Orientation.signs 32 0xa95090ba50baa0b9b5a9b0a9a097a095b084a97195719741a9b0b490b540843075baa095a175b084b0838473a173a0738073b543914390438043a97195715471754173417041504154314031a9b0b490)) = box27679_15_gram97_run0 := by decide +kernel

private def box27679_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram97_run0.bind (run row27679Orientation.signs 8 0xa95090ba50baa0b9b5a9b0a9a097a095))).map Grid.toRows)
private def box27679_15_gram97_run32 : Option (Grid 12) := box27679_15_gram97_run32Rows.map Grid.ofRows
private theorem box27679_15_gram97_run32_eq : (box27679_15_gram97_run0.bind (run row27679Orientation.signs 8 0xa95090ba50baa0b9b5a9b0a9a097a095)) = box27679_15_gram97_run32 := by decide +kernel

private theorem box27679_15_gram97_run : box27679_15_gram96_left.bind (run row27679Orientation.signs 40 0xa95090ba50baa0b9b5a9b0a9a097a095b084a97195719741a9b0b490b540843075baa095a175b084b0838473a173a0738073b543914390438043a97195715471754173417041504154314031a9b0b490) = box27679_15_gram97_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0xa95090ba50baa0b9b5a9b0a9a097a095b084a97195719741a9b0b490b540843075baa095a175b084b0838473a173a0738073b543914390438043a97195715471754173417041504154314031a9b0b490 box27679_15_gram97_run0_eq (box27679_15_gram97_run32_eq)

def box27679_15_gram97 : Tree 12 := .close 40 0xa95090ba50baa0b9b5a9b0a9a097a095b084a97195719741a9b0b490b540843075baa095a175b084b0838473a173a0738073b543914390438043a97195715471754173417041504154314031a9b0b490
private theorem box27679_15_gram97_checked : box27679_15_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram97_run (by decide +kernel)

private def box27679_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram96_right.bind (run row27679Orientation.signs 32 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175b084b083a9719571547197415031a9b0b790b4909740b54075baa095a175b384b0848473a173a0738073b543914390438043547173415341704150314031a9b0))).map Grid.toRows)
private def box27679_15_gram98_run0 : Option (Grid 12) := box27679_15_gram98_run0Rows.map Grid.ofRows
private theorem box27679_15_gram98_run0_eq : (box27679_15_gram96_right.bind (run row27679Orientation.signs 32 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175b084b083a9719571547197415031a9b0b790b4909740b54075baa095a175b384b0848473a173a0738073b543914390438043547173415341704150314031a9b0)) = box27679_15_gram98_run0 := by decide +kernel

private def box27679_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram98_run0.bind (run row27679Orientation.signs 32 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175))).map Grid.toRows)
private def box27679_15_gram98_run32 : Option (Grid 12) := box27679_15_gram98_run32Rows.map Grid.ofRows
private theorem box27679_15_gram98_run32_eq : (box27679_15_gram98_run0.bind (run row27679Orientation.signs 32 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175)) = box27679_15_gram98_run32 := by decide +kernel

private def box27679_15_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram98_run32.bind (run row27679Orientation.signs 20 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054))).map Grid.toRows)
private def box27679_15_gram98_run64 : Option (Grid 12) := box27679_15_gram98_run64Rows.map Grid.ofRows
private theorem box27679_15_gram98_run64_eq : (box27679_15_gram98_run32.bind (run row27679Orientation.signs 20 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054)) = box27679_15_gram98_run64 := by decide +kernel

private theorem box27679_15_gram98_run : box27679_15_gram96_right.bind (run row27679Orientation.signs 84 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175b084b083a9719571547197415031a9b0b790b4909740b54075baa095a175b384b0848473a173a0738073b543914390438043547173415341704150314031a9b0) = box27679_15_gram98_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175b084b083a9719571547197415031a9b0b790b4909740b54075baa095a175b384b0848473a173a0738073b543914390438043547173415341704150314031a9b0 box27679_15_gram98_run0_eq (run_from_eq row27679Orientation.signs 32 20 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175 box27679_15_gram98_run32_eq (box27679_15_gram98_run64_eq))

def box27679_15_gram98 : Tree 12 := .close 84 0xa7b4b783a471b790b490a490a190a0b9b0a9b3a7b387a387b7a5a375a175a8b4b5a4b084a854a054a971a47154715371a9b0a4b0b790b490b540854075baa0b9b0a9b0a7a197a095a17585b4b084a97195715471a9b0b790b490a190b54075baa0b9b5a7a095a175b084b083a9719571547197415031a9b0b790b4909740b54075baa095a175b384b0848473a173a0738073b543914390438043547173415341704150314031a9b0
private theorem box27679_15_gram98_checked : box27679_15_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram98_run (by decide +kernel)

def box27679_15_gram96 : Tree 12 := .split 103 0x75baa387a095a375a175b084a854a473a073b543a971a47154715341a9b0b790b490854075baa387a095a175b084a8545031a9b0b790b490854075ba85a7a095b084a854a073b543a971a471547153415031a9b0b790b490854075baa387a095a175b084a854a473a073b543a971a471547153415031a9b0b790b490854075ba85a7a387a095a175b084a854a073b543a971a47154715341b790b490854075baa387a095a175b084a854b543a9719571a4715471b490854075ba5041b790a175b08484738073b543974173417041 3 4 (152039129734720) box27679_15_gram97 box27679_15_gram98
private theorem box27679_15_gram96_checked : box27679_15_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram94_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram96_run box27679_15_gram96_left_eq box27679_15_gram96_right_eq box27679_15_gram97_checked box27679_15_gram98_checked

def box27679_15_gram94 : Tree 12 := .split 24 0xa354a471547175baa175b543547175bab54350435471b790b490a397b0839740b3848073914390438043734170414031 1 7 (-116406067224487) box27679_15_gram95 box27679_15_gram96
private theorem box27679_15_gram94_checked : box27679_15_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram94_run box27679_15_gram94_left_eq box27679_15_gram94_right_eq box27679_15_gram95_checked box27679_15_gram96_checked

def box27679_15_gram90 : Tree 12 := .split 0 0x0 3 4 (149716616330681) box27679_15_gram91 box27679_15_gram94
private theorem box27679_15_gram90_checked : box27679_15_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram90_run box27679_15_gram90_left_eq box27679_15_gram90_right_eq box27679_15_gram91_checked box27679_15_gram94_checked

def box27679_15_gram86 : Tree 12 := .split 5 0x90438043754154314031 1 7 (-120526528904053) box27679_15_gram87 box27679_15_gram90
theorem box27679_15_gram86_checked : box27679_15_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram86_run box27679_15_gram86_left_eq box27679_15_gram86_right_eq box27679_15_gram87_checked box27679_15_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
