module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

/-! # Gram checks for row 12077 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_7_gram62_run : box12077_7_gram16_right.bind (run row12077Orientation.signs 0 0x0) = box12077_7_gram16_right :=
  run_from_zero row12077Orientation.signs 0 box12077_7_gram16_right

private def box12077_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram16_right 0 0 8 10 (-67545793703079) false).map Grid.toRows)
private def box12077_7_gram62_left : Option (Grid 12) := box12077_7_gram62_leftRows.map Grid.ofRows
private theorem box12077_7_gram62_left_eq : splitChild? row12077Orientation.signs box12077_7_gram16_right 0 0 8 10 (-67545793703079) false = box12077_7_gram62_left := by decide +kernel

private def box12077_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram16_right 0 0 8 10 (-67545793703079) true).map Grid.toRows)
private def box12077_7_gram62_right : Option (Grid 12) := box12077_7_gram62_rightRows.map Grid.ofRows
private theorem box12077_7_gram62_right_eq : splitChild? row12077Orientation.signs box12077_7_gram16_right 0 0 8 10 (-67545793703079) true = box12077_7_gram62_right := by decide +kernel

private def box12077_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram62_left.bind (run row12077Orientation.signs 10 0xba86a685658282a6a6b8ba86a6b9a9b8a685a285))).map Grid.toRows)
private def box12077_7_gram63_run0 : Option (Grid 12) := box12077_7_gram63_run0Rows.map Grid.ofRows
private theorem box12077_7_gram63_run0_eq : (box12077_7_gram62_left.bind (run row12077Orientation.signs 10 0xba86a685658282a6a6b8ba86a6b9a9b8a685a285)) = box12077_7_gram63_run0 := by decide +kernel

private theorem box12077_7_gram63_run : box12077_7_gram62_left.bind (run row12077Orientation.signs 10 0xba86a685658282a6a6b8ba86a6b9a9b8a685a285) = box12077_7_gram63_run0 :=
  box12077_7_gram63_run0_eq

def box12077_7_gram63 : Tree 12 := .close 10 0xba86a685658282a6a6b8ba86a6b9a9b8a685a285
private theorem box12077_7_gram63_checked : box12077_7_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram63_run (by decide +kernel)

private def box12077_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram62_right.bind (run row12077Orientation.signs 12 0x50b8b0a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_7_gram64_run0 : Option (Grid 12) := box12077_7_gram64_run0Rows.map Grid.ofRows
private theorem box12077_7_gram64_run0_eq : (box12077_7_gram62_right.bind (run row12077Orientation.signs 12 0x50b8b0a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085a083)) = box12077_7_gram64_run0 := by decide +kernel

private theorem box12077_7_gram64_run : box12077_7_gram62_right.bind (run row12077Orientation.signs 12 0x50b8b0a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085a083) = box12077_7_gram64_run0 :=
  box12077_7_gram64_run0_eq

private def box12077_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram64_run0 0 0 10 11 (-67545793703079) false).map Grid.toRows)
private def box12077_7_gram64_left : Option (Grid 12) := box12077_7_gram64_leftRows.map Grid.ofRows
private theorem box12077_7_gram64_left_eq : splitChild? row12077Orientation.signs box12077_7_gram64_run0 0 0 10 11 (-67545793703079) false = box12077_7_gram64_left := by decide +kernel

private def box12077_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram64_run0 0 0 10 11 (-67545793703079) true).map Grid.toRows)
private def box12077_7_gram64_right : Option (Grid 12) := box12077_7_gram64_rightRows.map Grid.ofRows
private theorem box12077_7_gram64_right_eq : splitChild? row12077Orientation.signs box12077_7_gram64_run0 0 0 10 11 (-67545793703079) true = box12077_7_gram64_right := by decide +kernel

private def box12077_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram64_left.bind (run row12077Orientation.signs 10 0x65b9b5a790b675a8a28687ba84bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_7_gram65_run0 : Option (Grid 12) := box12077_7_gram65_run0Rows.map Grid.ofRows
private theorem box12077_7_gram65_run0_eq : (box12077_7_gram64_left.bind (run row12077Orientation.signs 10 0x65b9b5a790b675a8a28687ba84bab4a9a9b8a6b8)) = box12077_7_gram65_run0 := by decide +kernel

private theorem box12077_7_gram65_run : box12077_7_gram64_left.bind (run row12077Orientation.signs 10 0x65b9b5a790b675a8a28687ba84bab4a9a9b8a6b8) = box12077_7_gram65_run0 :=
  box12077_7_gram65_run0_eq

private def box12077_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram65_run0 0 0 8 10 (-44346197587930) false).map Grid.toRows)
private def box12077_7_gram65_left : Option (Grid 12) := box12077_7_gram65_leftRows.map Grid.ofRows
private theorem box12077_7_gram65_left_eq : splitChild? row12077Orientation.signs box12077_7_gram65_run0 0 0 8 10 (-44346197587930) false = box12077_7_gram65_left := by decide +kernel

private def box12077_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram65_run0 0 0 8 10 (-44346197587930) true).map Grid.toRows)
private def box12077_7_gram65_right : Option (Grid 12) := box12077_7_gram65_rightRows.map Grid.ofRows
private theorem box12077_7_gram65_right_eq : splitChild? row12077Orientation.signs box12077_7_gram65_run0 0 0 8 10 (-44346197587930) true = box12077_7_gram65_right := by decide +kernel

private def box12077_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram65_left.bind (run row12077Orientation.signs 32 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b876a8b5a8b3a863a860a8b5a7b3a7a387a9b6a8b687a6b4a684a6ba86a376a68575b450926582403187ba74ba54bab4a9a9b8a6b890b882a6ba8682a5a685a285))).map Grid.toRows)
private def box12077_7_gram66_run0 : Option (Grid 12) := box12077_7_gram66_run0Rows.map Grid.ofRows
private theorem box12077_7_gram66_run0_eq : (box12077_7_gram65_left.bind (run row12077Orientation.signs 32 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b876a8b5a8b3a863a860a8b5a7b3a7a387a9b6a8b687a6b4a684a6ba86a376a68575b450926582403187ba74ba54bab4a9a9b8a6b890b882a6ba8682a5a685a285)) = box12077_7_gram66_run0 := by decide +kernel

private def box12077_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram66_run0.bind (run row12077Orientation.signs 16 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b8))).map Grid.toRows)
private def box12077_7_gram66_run32 : Option (Grid 12) := box12077_7_gram66_run32Rows.map Grid.ofRows
private theorem box12077_7_gram66_run32_eq : (box12077_7_gram66_run0.bind (run row12077Orientation.signs 16 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b8)) = box12077_7_gram66_run32 := by decide +kernel

private theorem box12077_7_gram66_run : box12077_7_gram65_left.bind (run row12077Orientation.signs 48 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b876a8b5a8b3a863a860a8b5a7b3a7a387a9b6a8b687a6b4a684a6ba86a376a68575b450926582403187ba74ba54bab4a9a9b8a6b890b882a6ba8682a5a685a285) = box12077_7_gram66_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b876a8b5a8b3a863a860a8b5a7b3a7a387a9b6a8b687a6b4a684a6ba86a376a68575b450926582403187ba74ba54bab4a9a9b8a6b890b882a6ba8682a5a685a285 box12077_7_gram66_run0_eq (box12077_7_gram66_run32_eq)

def box12077_7_gram66 : Tree 12 := .close 48 0x406360526471436140316130431076ba74ba43bab4a9a9b8a6b865b850b840b876a8b5a8b3a863a860a8b5a7b3a7a387a9b6a8b687a6b4a684a6ba86a376a68575b450926582403187ba74ba54bab4a9a9b8a6b890b882a6ba8682a5a685a285
private theorem box12077_7_gram66_checked : box12077_7_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram66_run (by decide +kernel)

private def box12077_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram65_right.bind (run row12077Orientation.signs 32 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b6409590545062603240313260431054bab3a860a8a3b790b6b5864095a08350626032326065b8b3a860a8b5a790b6a3766032a380326054bab4a9a9b8a6b8a0b890b875a865a854a8b0a860a8a083))).map Grid.toRows)
private def box12077_7_gram67_run0 : Option (Grid 12) := box12077_7_gram67_run0Rows.map Grid.ofRows
private theorem box12077_7_gram67_run0_eq : (box12077_7_gram65_right.bind (run row12077Orientation.signs 32 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b6409590545062603240313260431054bab3a860a8a3b790b6b5864095a08350626032326065b8b3a860a8b5a790b6a3766032a380326054bab4a9a9b8a6b8a0b890b875a865a854a8b0a860a8a083)) = box12077_7_gram67_run0 := by decide +kernel

private def box12077_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram67_run0.bind (run row12077Orientation.signs 32 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b64095905450626032403132604310))).map Grid.toRows)
private def box12077_7_gram67_run32 : Option (Grid 12) := box12077_7_gram67_run32Rows.map Grid.ofRows
private theorem box12077_7_gram67_run32_eq : (box12077_7_gram67_run0.bind (run row12077Orientation.signs 32 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b64095905450626032403132604310)) = box12077_7_gram67_run32 := by decide +kernel

private def box12077_7_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram67_run32.bind (run row12077Orientation.signs 27 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a0835092))).map Grid.toRows)
private def box12077_7_gram67_run64 : Option (Grid 12) := box12077_7_gram67_run64Rows.map Grid.ofRows
private theorem box12077_7_gram67_run64_eq : (box12077_7_gram67_run32.bind (run row12077Orientation.signs 27 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a0835092)) = box12077_7_gram67_run64 := by decide +kernel

private theorem box12077_7_gram67_run : box12077_7_gram65_right.bind (run row12077Orientation.signs 91 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b6409590545062603240313260431054bab3a860a8a3b790b6b5864095a08350626032326065b8b3a860a8b5a790b6a3766032a380326054bab4a9a9b8a6b8a0b890b875a865a854a8b0a860a8a083) = box12077_7_gram67_run64 :=
  run_from_eq row12077Orientation.signs 32 59 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b6409590545062603240313260431054bab3a860a8a3b790b6b5864095a08350626032326065b8b3a860a8b5a790b6a3766032a380326054bab4a9a9b8a6b8a0b890b875a865a854a8b0a860a8a083 box12077_7_gram67_run0_eq (run_from_eq row12077Orientation.signs 32 27 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b64095905450626032403132604310 box12077_7_gram67_run32_eq (box12077_7_gram67_run64_eq))

def box12077_7_gram67 : Tree 12 := .close 91 0x109591a451a4a1835062913281a051a06590549095803260a95093b890b8b3a860a8a3b780a6409590a4a394a194a094a064a08350929132603240319580326091302130431093b8b3a86098a3b790a4a3944031431093b8b3a8a3b7409540314310b3a8a3b790b6409590545062603240313260431054bab3a860a8a3b790b6b5864095a08350626032326065b8b3a860a8b5a790b6a3766032a380326054bab4a9a9b8a6b8a0b890b875a865a854a8b0a860a8a083
private theorem box12077_7_gram67_checked : box12077_7_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram67_run (by decide +kernel)

def box12077_7_gram65 : Tree 12 := .split 10 0x65b9b5a790b675a8a28687ba84bab4a9a9b8a6b8 8 10 (-44346197587930) box12077_7_gram66 box12077_7_gram67
private theorem box12077_7_gram65_checked : box12077_7_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram65_run box12077_7_gram65_left_eq box12077_7_gram65_right_eq box12077_7_gram66_checked box12077_7_gram67_checked

private def box12077_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram64_right.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0b5803260431060b8b0a840a6a286a062a652403165a0a28682a5a652a28665a0a25043ba50926032a380326090b860b8b0a860a890b6a08360a8a376a6b8a0b8))).map Grid.toRows)
private def box12077_7_gram68_run0 : Option (Grid 12) := box12077_7_gram68_run0Rows.map Grid.ofRows
private theorem box12077_7_gram68_run0_eq : (box12077_7_gram64_right.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0b5803260431060b8b0a840a6a286a062a652403165a0a28682a5a652a28665a0a25043ba50926032a380326090b860b8b0a860a890b6a08360a8a376a6b8a0b8)) = box12077_7_gram68_run0 := by decide +kernel

private def box12077_7_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram68_run0.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0))).map Grid.toRows)
private def box12077_7_gram68_run32 : Option (Grid 12) := box12077_7_gram68_run32Rows.map Grid.ofRows
private theorem box12077_7_gram68_run32_eq : (box12077_7_gram68_run0.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0)) = box12077_7_gram68_run32 := by decide +kernel

private def box12077_7_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram68_run32.bind (run row12077Orientation.signs 14 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b8))).map Grid.toRows)
private def box12077_7_gram68_run64 : Option (Grid 12) := box12077_7_gram68_run64Rows.map Grid.ofRows
private theorem box12077_7_gram68_run64_eq : (box12077_7_gram68_run32.bind (run row12077Orientation.signs 14 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b8)) = box12077_7_gram68_run64 := by decide +kernel

private theorem box12077_7_gram68_run : box12077_7_gram64_right.bind (run row12077Orientation.signs 78 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0b5803260431060b8b0a840a6a286a062a652403165a0a28682a5a652a28665a0a25043ba50926032a380326090b860b8b0a860a890b6a08360a8a376a6b8a0b8) = box12077_7_gram68_run64 :=
  run_from_eq row12077Orientation.signs 32 46 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0b5803260431060b8b0a840a6a286a062a652403165a0a28682a5a652a28665a0a25043ba50926032a380326090b860b8b0a860a890b6a08360a8a376a6b8a0b8 box12077_7_gram68_run0_eq (run_from_eq row12077Orientation.signs 32 14 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0 box12077_7_gram68_run32_eq (box12077_7_gram68_run64_eq))

def box12077_7_gram68 : Tree 12 := .close 78 0x60b990b8b096809690a4a094603240313260a95063204310a0b890b86098a8b690b680a64095a06490545062a6526032403165a03260431054bab4a9a9b890b860b8b0a890b680a640a6ba86a986b586a286a062a6526032403165a0b5803260431060b8b0a840a6a286a062a652403165a0a28682a5a652a28665a0a25043ba50926032a380326090b860b8b0a860a890b6a08360a8a376a6b8a0b8
private theorem box12077_7_gram68_checked : box12077_7_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram68_run (by decide +kernel)

def box12077_7_gram64 : Tree 12 := .split 12 0x50b8b0a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085a083 10 11 (-67545793703079) box12077_7_gram65 box12077_7_gram68
private theorem box12077_7_gram64_checked : box12077_7_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram64_run box12077_7_gram64_left_eq box12077_7_gram64_right_eq box12077_7_gram65_checked box12077_7_gram68_checked

def box12077_7_gram62 : Tree 12 := .split 0 0x0 8 10 (-67545793703079) box12077_7_gram63 box12077_7_gram64
theorem box12077_7_gram62_checked : box12077_7_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram62_run box12077_7_gram62_left_eq box12077_7_gram62_right_eq box12077_7_gram63_checked box12077_7_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
