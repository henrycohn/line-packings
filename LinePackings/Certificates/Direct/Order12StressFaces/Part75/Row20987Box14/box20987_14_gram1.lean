module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14.Bounds

/-! # Gram checks for row 20987 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram0_left.bind (run row20987Orientation.signs 19 0x5410502121303210b07321537032213032102153213032102153321021303210215321303210))).map Grid.toRows)
private def box20987_14_gram1_run0 : Option (Grid 12) := box20987_14_gram1_run0Rows.map Grid.ofRows
private theorem box20987_14_gram1_run0_eq : (box20987_14_gram0_left.bind (run row20987Orientation.signs 19 0x5410502121303210b07321537032213032102153213032102153321021303210215321303210)) = box20987_14_gram1_run0 := by decide +kernel

private theorem box20987_14_gram1_run : box20987_14_gram0_left.bind (run row20987Orientation.signs 19 0x5410502121303210b07321537032213032102153213032102153321021303210215321303210) = box20987_14_gram1_run0 :=
  box20987_14_gram1_run0_eq

private def box20987_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram1_run0 0 0 0 11 (9331304126836) false).map Grid.toRows)
private def box20987_14_gram1_left : Option (Grid 12) := box20987_14_gram1_leftRows.map Grid.ofRows
private theorem box20987_14_gram1_left_eq : splitChild? row20987Orientation.signs box20987_14_gram1_run0 0 0 0 11 (9331304126836) false = box20987_14_gram1_left := by decide +kernel

private def box20987_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram1_run0 0 0 0 11 (9331304126836) true).map Grid.toRows)
private def box20987_14_gram1_right : Option (Grid 12) := box20987_14_gram1_rightRows.map Grid.ofRows
private theorem box20987_14_gram1_right_eq : splitChild? row20987Orientation.signs box20987_14_gram1_run0 0 0 0 11 (9331304126836) true = box20987_14_gram1_right := by decide +kernel

private def box20987_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_14_gram2_run0 : Option (Grid 12) := box20987_14_gram2_run0Rows.map Grid.ofRows
private theorem box20987_14_gram2_run0_eq : (box20987_14_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_14_gram2_run0 := by decide +kernel

private theorem box20987_14_gram2_run : box20987_14_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_14_gram2_run0 :=
  box20987_14_gram2_run0_eq

def box20987_14_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_14_gram2_checked : box20987_14_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram2_run (by decide +kernel)

private theorem box20987_14_gram3_run : box20987_14_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_14_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_14_gram1_right

private def box20987_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram1_right 0 0 0 7 (80763580617739) false).map Grid.toRows)
private def box20987_14_gram3_left : Option (Grid 12) := box20987_14_gram3_leftRows.map Grid.ofRows
private theorem box20987_14_gram3_left_eq : splitChild? row20987Orientation.signs box20987_14_gram1_right 0 0 0 7 (80763580617739) false = box20987_14_gram3_left := by decide +kernel

private def box20987_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram1_right 0 0 0 7 (80763580617739) true).map Grid.toRows)
private def box20987_14_gram3_right : Option (Grid 12) := box20987_14_gram3_rightRows.map Grid.ofRows
private theorem box20987_14_gram3_right_eq : splitChild? row20987Orientation.signs box20987_14_gram1_right 0 0 0 7 (80763580617739) true = box20987_14_gram3_right := by decide +kernel

private def box20987_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram3_left.bind (run row20987Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20987_14_gram4_run0 : Option (Grid 12) := box20987_14_gram4_run0Rows.map Grid.ofRows
private theorem box20987_14_gram4_run0_eq : (box20987_14_gram3_left.bind (run row20987Orientation.signs 3 0x754171407130)) = box20987_14_gram4_run0 := by decide +kernel

private theorem box20987_14_gram4_run : box20987_14_gram3_left.bind (run row20987Orientation.signs 3 0x754171407130) = box20987_14_gram4_run0 :=
  box20987_14_gram4_run0_eq

def box20987_14_gram4 : Tree 12 := .close 3 0x754171407130
private theorem box20987_14_gram4_checked : box20987_14_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram4_run (by decide +kernel)

private def box20987_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram3_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20987_14_gram5_run0 : Option (Grid 12) := box20987_14_gram5_run0Rows.map Grid.ofRows
private theorem box20987_14_gram5_run0_eq : (box20987_14_gram3_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_14_gram5_run0 := by decide +kernel

private theorem box20987_14_gram5_run : box20987_14_gram3_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_14_gram5_run0 :=
  box20987_14_gram5_run0_eq

private def box20987_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram5_run0 0 0 0 11 (42664315076490) false).map Grid.toRows)
private def box20987_14_gram5_left : Option (Grid 12) := box20987_14_gram5_leftRows.map Grid.ofRows
private theorem box20987_14_gram5_left_eq : splitChild? row20987Orientation.signs box20987_14_gram5_run0 0 0 0 11 (42664315076490) false = box20987_14_gram5_left := by decide +kernel

private def box20987_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram5_run0 0 0 0 11 (42664315076490) true).map Grid.toRows)
private def box20987_14_gram5_right : Option (Grid 12) := box20987_14_gram5_rightRows.map Grid.ofRows
private theorem box20987_14_gram5_right_eq : splitChild? row20987Orientation.signs box20987_14_gram5_run0 0 0 0 11 (42664315076490) true = box20987_14_gram5_right := by decide +kernel

private def box20987_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram5_left.bind (run row20987Orientation.signs 5 0xb130b674b540b340b430))).map Grid.toRows)
private def box20987_14_gram6_run0 : Option (Grid 12) := box20987_14_gram6_run0Rows.map Grid.ofRows
private theorem box20987_14_gram6_run0_eq : (box20987_14_gram5_left.bind (run row20987Orientation.signs 5 0xb130b674b540b340b430)) = box20987_14_gram6_run0 := by decide +kernel

private theorem box20987_14_gram6_run : box20987_14_gram5_left.bind (run row20987Orientation.signs 5 0xb130b674b540b340b430) = box20987_14_gram6_run0 :=
  box20987_14_gram6_run0_eq

private def box20987_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram6_run0 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20987_14_gram6_left : Option (Grid 12) := box20987_14_gram6_leftRows.map Grid.ofRows
private theorem box20987_14_gram6_left_eq : splitChild? row20987Orientation.signs box20987_14_gram6_run0 0 0 0 7 (104786611511271) false = box20987_14_gram6_left := by decide +kernel

private def box20987_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram6_run0 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20987_14_gram6_right : Option (Grid 12) := box20987_14_gram6_rightRows.map Grid.ofRows
private theorem box20987_14_gram6_right_eq : splitChild? row20987Orientation.signs box20987_14_gram6_run0 0 0 0 7 (104786611511271) true = box20987_14_gram6_right := by decide +kernel

private def box20987_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram6_left.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b4759175657450747354715490547054b5736543605294b190515341504165705470b5407540b130541093b891b594759175507487b3b57380736543547153717541b470b3707640734071407130))).map Grid.toRows)
private def box20987_14_gram7_run0 : Option (Grid 12) := box20987_14_gram7_run0Rows.map Grid.ofRows
private theorem box20987_14_gram7_run0_eq : (box20987_14_gram6_left.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b4759175657450747354715490547054b5736543605294b190515341504165705470b5407540b130541093b891b594759175507487b3b57380736543547153717541b470b3707640734071407130)) = box20987_14_gram7_run0 := by decide +kernel

private def box20987_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram7_run0.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b475917565745074735471549054))).map Grid.toRows)
private def box20987_14_gram7_run32 : Option (Grid 12) := box20987_14_gram7_run32Rows.map Grid.ofRows
private theorem box20987_14_gram7_run32_eq : (box20987_14_gram7_run0.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b475917565745074735471549054)) = box20987_14_gram7_run32 := by decide +kernel

private def box20987_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram7_run32.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b5979475))).map Grid.toRows)
private def box20987_14_gram7_run64 : Option (Grid 12) := box20987_14_gram7_run64Rows.map Grid.ofRows
private theorem box20987_14_gram7_run64_eq : (box20987_14_gram7_run32.bind (run row20987Orientation.signs 32 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b5979475)) = box20987_14_gram7_run64 := by decide +kernel

private def box20987_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram7_run64.bind (run row20987Orientation.signs 5 0x86a996a898a698548453))).map Grid.toRows)
private def box20987_14_gram7_run96 : Option (Grid 12) := box20987_14_gram7_run96Rows.map Grid.ofRows
private theorem box20987_14_gram7_run96_eq : (box20987_14_gram7_run64.bind (run row20987Orientation.signs 5 0x86a996a898a698548453)) = box20987_14_gram7_run96 := by decide +kernel

private theorem box20987_14_gram7_run : box20987_14_gram6_left.bind (run row20987Orientation.signs 101 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b4759175657450747354715490547054b5736543605294b190515341504165705470b5407540b130541093b891b594759175507487b3b57380736543547153717541b470b3707640734071407130) = box20987_14_gram7_run96 :=
  run_from_eq row20987Orientation.signs 32 69 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b4759175657450747354715490547054b5736543605294b190515341504165705470b5407540b130541093b891b594759175507487b3b57380736543547153717541b470b3707640734071407130 box20987_14_gram7_run0_eq (run_from_eq row20987Orientation.signs 32 37 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b475917565745074735471549054 box20987_14_gram7_run32_eq (run_from_eq row20987Orientation.signs 32 5 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b5979475 box20987_14_gram7_run64_eq (box20987_14_gram7_run96_eq)))

def box20987_14_gram7 : Tree 12 := .close 101 0x86a996a898a698548453537196b094b0b690b6408640854085b980b986a990b7b59790757364985484536052537197b096b094b0b690b4705470b640764085406340714085b9b59794759075657450747354705497b384b390b380b36543605298719371537197b07640b5407540b3406340714093b790b797b591b5b4759175657450747354715490547054b5736543605294b190515341504165705470b5407540b130541093b891b594759175507487b3b57380736543547153717541b470b3707640734071407130
private theorem box20987_14_gram7_checked : box20987_14_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram7_run (by decide +kernel)

private def box20987_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram6_right.bind (run row20987Orientation.signs 32 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b15371905173b042b032b0b470b370b270b64063407140b430b130713094b791b5917570b3b573b173b07371436072b532753273b032b0b470b370b27076407140))).map Grid.toRows)
private def box20987_14_gram8_run0 : Option (Grid 12) := box20987_14_gram8_run0Rows.map Grid.ofRows
private theorem box20987_14_gram8_run0_eq : (box20987_14_gram6_right.bind (run row20987Orientation.signs 32 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b15371905173b042b032b0b470b370b270b64063407140b430b130713094b791b5917570b3b573b173b07371436072b532753273b032b0b470b370b27076407140)) = box20987_14_gram8_run0 := by decide +kernel

private def box20987_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram8_run0.bind (run row20987Orientation.signs 32 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b1))).map Grid.toRows)
private def box20987_14_gram8_run32 : Option (Grid 12) := box20987_14_gram8_run32Rows.map Grid.ofRows
private theorem box20987_14_gram8_run32_eq : (box20987_14_gram8_run0.bind (run row20987Orientation.signs 32 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b1)) = box20987_14_gram8_run32 := by decide +kernel

private theorem box20987_14_gram8_run : box20987_14_gram6_right.bind (run row20987Orientation.signs 64 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b15371905173b042b032b0b470b370b270b64063407140b430b130713094b791b5917570b3b573b173b07371436072b532753273b032b0b470b370b27076407140) = box20987_14_gram8_run32 :=
  run_from_eq row20987Orientation.signs 32 32 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b15371905173b042b032b0b470b370b270b64063407140b430b130713094b791b5917570b3b573b173b07371436072b532753273b032b0b470b370b27076407140 box20987_14_gram8_run0_eq (box20987_14_gram8_run32_eq)

def box20987_14_gram8 : Tree 12 := .close 64 0x84a684a5a485859498738573a4637532543197b094b098408640a5b9a3b953b993b890b793b5937593b4905487b384b380b3ba635042b532753297b194b154b15371905173b042b032b0b470b370b270b64063407140b430b130713094b791b5917570b3b573b173b07371436072b532753273b032b0b470b370b27076407140
private theorem box20987_14_gram8_checked : box20987_14_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_14_gram8_run (by decide +kernel)

def box20987_14_gram6 : Tree 12 := .split 5 0xb130b674b540b340b430 0 7 (104786611511271) box20987_14_gram7 box20987_14_gram8
private theorem box20987_14_gram6_checked : box20987_14_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_14_gram6_run box20987_14_gram6_left_eq box20987_14_gram6_right_eq box20987_14_gram7_checked box20987_14_gram8_checked

private def box20987_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram5_right.bind (run row20987Orientation.signs 1 0xb430))).map Grid.toRows)
private def box20987_14_gram9_run0 : Option (Grid 12) := box20987_14_gram9_run0Rows.map Grid.ofRows
private theorem box20987_14_gram9_run0_eq : (box20987_14_gram5_right.bind (run row20987Orientation.signs 1 0xb430)) = box20987_14_gram9_run0 := by decide +kernel

private theorem box20987_14_gram9_run : box20987_14_gram5_right.bind (run row20987Orientation.signs 1 0xb430) = box20987_14_gram9_run0 :=
  box20987_14_gram9_run0_eq

private def box20987_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram9_run0 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20987_14_gram9_left : Option (Grid 12) := box20987_14_gram9_leftRows.map Grid.ofRows
private theorem box20987_14_gram9_left_eq : splitChild? row20987Orientation.signs box20987_14_gram9_run0 0 0 0 7 (104786611511271) false = box20987_14_gram9_left := by decide +kernel

private def box20987_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram9_run0 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20987_14_gram9_right : Option (Grid 12) := box20987_14_gram9_rightRows.map Grid.ofRows
private theorem box20987_14_gram9_right_eq : splitChild? row20987Orientation.signs box20987_14_gram9_run0 0 0 0 7 (104786611511271) true = box20987_14_gram9_right := by decide +kernel

private def box20987_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram9_left.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b591b5b475947584759175b57465745074735471547054654360525341504165705470b5407540b13050736543547153717541b470b37032707640734071407130))).map Grid.toRows)
private def box20987_14_gram10_run0 : Option (Grid 12) := box20987_14_gram10_run0Rows.map Grid.ofRows
private theorem box20987_14_gram10_run0_eq : (box20987_14_gram9_left.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b591b5b475947584759175b57465745074735471547054654360525341504165705470b5407540b13050736543547153717541b470b37032707640734071407130)) = box20987_14_gram10_run0 := by decide +kernel

private def box20987_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_run0.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b5))).map Grid.toRows)
private def box20987_14_gram10_run32 : Option (Grid 12) := box20987_14_gram10_run32Rows.map Grid.ofRows
private theorem box20987_14_gram10_run32_eq : (box20987_14_gram10_run0.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b5)) = box20987_14_gram10_run32 := by decide +kernel

private def box20987_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_run32.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0))).map Grid.toRows)
private def box20987_14_gram10_run64 : Option (Grid 12) := box20987_14_gram10_run64Rows.map Grid.ofRows
private theorem box20987_14_gram10_run64_eq : (box20987_14_gram10_run32.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0)) = box20987_14_gram10_run64 := by decide +kernel

private def box20987_14_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_run64.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371))).map Grid.toRows)
private def box20987_14_gram10_run96 : Option (Grid 12) := box20987_14_gram10_run96Rows.map Grid.ofRows
private theorem box20987_14_gram10_run96_eq : (box20987_14_gram10_run64.bind (run row20987Orientation.signs 32 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371)) = box20987_14_gram10_run96 := by decide +kernel

private def box20987_14_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_run96.bind (run row20987Orientation.signs 6 0xa38465747364905460527642))).map Grid.toRows)
private def box20987_14_gram10_run128 : Option (Grid 12) := box20987_14_gram10_run128Rows.map Grid.ofRows
private theorem box20987_14_gram10_run128_eq : (box20987_14_gram10_run96.bind (run row20987Orientation.signs 6 0xa38465747364905460527642)) = box20987_14_gram10_run128 := by decide +kernel

private theorem box20987_14_gram10_run : box20987_14_gram9_left.bind (run row20987Orientation.signs 134 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b591b5b475947584759175b57465745074735471547054654360525341504165705470b5407540b13050736543547153717541b470b37032707640734071407130) = box20987_14_gram10_run128 :=
  run_from_eq row20987Orientation.signs 32 102 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b591b5b475947584759175b57465745074735471547054654360525341504165705470b5407540b13050736543547153717541b470b37032707640734071407130 box20987_14_gram10_run0_eq (run_from_eq row20987Orientation.signs 32 70 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b5 box20987_14_gram10_run32_eq (run_from_eq row20987Orientation.signs 32 38 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0 box20987_14_gram10_run64_eq (run_from_eq row20987Orientation.signs 32 6 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371 box20987_14_gram10_run96_eq (box20987_14_gram10_run128_eq))))

private def box20987_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram10_run128 0 0 0 11 (59330820551317) false).map Grid.toRows)
private def box20987_14_gram10_left : Option (Grid 12) := box20987_14_gram10_leftRows.map Grid.ofRows
private theorem box20987_14_gram10_left_eq : splitChild? row20987Orientation.signs box20987_14_gram10_run128 0 0 0 11 (59330820551317) false = box20987_14_gram10_left := by decide +kernel

private def box20987_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram10_run128 0 0 0 11 (59330820551317) true).map Grid.toRows)
private def box20987_14_gram10_right : Option (Grid 12) := box20987_14_gram10_rightRows.map Grid.ofRows
private theorem box20987_14_gram10_right_eq : splitChild? row20987Orientation.signs box20987_14_gram10_run128 0 0 0 11 (59330820551317) true = box20987_14_gram10_right := by decide +kernel

private def box20987_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_left.bind (run row20987Orientation.signs 32 0xa57676a5a795a7656574a783a583875397b076408540a5b985b9a3b953b993b890b8b59793759354905480b3ba638043605297b094b0b3709840b640b540b3406340))).map Grid.toRows)
private def box20987_14_gram11_run0 : Option (Grid 12) := box20987_14_gram11_run0Rows.map Grid.ofRows
private theorem box20987_14_gram11_run0_eq : (box20987_14_gram10_left.bind (run row20987Orientation.signs 32 0xa57676a5a795a7656574a783a583875397b076408540a5b985b9a3b953b993b890b8b59793759354905480b3ba638043605297b094b0b3709840b640b540b3406340)) = box20987_14_gram11_run0 := by decide +kernel

private def box20987_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram11_run0.bind (run row20987Orientation.signs 1 0xa576))).map Grid.toRows)
private def box20987_14_gram11_run32 : Option (Grid 12) := box20987_14_gram11_run32Rows.map Grid.ofRows
private theorem box20987_14_gram11_run32_eq : (box20987_14_gram11_run0.bind (run row20987Orientation.signs 1 0xa576)) = box20987_14_gram11_run32 := by decide +kernel

private theorem box20987_14_gram11_run : box20987_14_gram10_left.bind (run row20987Orientation.signs 33 0xa57676a5a795a7656574a783a583875397b076408540a5b985b9a3b953b993b890b8b59793759354905480b3ba638043605297b094b0b3709840b640b540b3406340) = box20987_14_gram11_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0xa57676a5a795a7656574a783a583875397b076408540a5b985b9a3b953b993b890b8b59793759354905480b3ba638043605297b094b0b3709840b640b540b3406340 box20987_14_gram11_run0_eq (box20987_14_gram11_run32_eq)

def box20987_14_gram11 : Tree 12 := .close 33 0xa57676a5a795a7656574a783a583875397b076408540a5b985b9a3b953b993b890b8b59793759354905480b3ba638043605297b094b0b3709840b640b540b3406340
private theorem box20987_14_gram11_checked : box20987_14_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram11_run (by decide +kernel)

private def box20987_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram10_right.bind (run row20987Orientation.signs 8 0x40b880b480b384535371b470b370b340))).map Grid.toRows)
private def box20987_14_gram12_run0 : Option (Grid 12) := box20987_14_gram12_run0Rows.map Grid.ofRows
private theorem box20987_14_gram12_run0_eq : (box20987_14_gram10_right.bind (run row20987Orientation.signs 8 0x40b880b480b384535371b470b370b340)) = box20987_14_gram12_run0 := by decide +kernel

private theorem box20987_14_gram12_run : box20987_14_gram10_right.bind (run row20987Orientation.signs 8 0x40b880b480b384535371b470b370b340) = box20987_14_gram12_run0 :=
  box20987_14_gram12_run0_eq

def box20987_14_gram12 : Tree 12 := .close 8 0x40b880b480b384535371b470b370b340
private theorem box20987_14_gram12_checked : box20987_14_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box20987_14_gram12_run (by decide +kernel)

def box20987_14_gram10 : Tree 12 := .split 134 0xa3846574736490546052764294b0b6707640634090548453425365436052537194b065747364654376425371634085b9b475427098407640736471549054705480b380738453425360525371b540b340634085b9b475b574657450747364654360529871537197b094b0b47054707640b5406340714065747364915471549054705487b365436052537194b0b47054707640b34063409175657450747364905470546543605294b0b4705470764063409475907590b4657450746543605253719451905176407540714097b591b5b475947584759175b57465745074735471547054654360525341504165705470b5407540b13050736543547153717541b470b37032707640734071407130 0 11 (59330820551317) box20987_14_gram11 box20987_14_gram12
private theorem box20987_14_gram10_checked : box20987_14_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box20987_14_gram10_run box20987_14_gram10_left_eq box20987_14_gram10_right_eq box20987_14_gram11_checked box20987_14_gram12_checked

private def box20987_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram9_right.bind (run row20987Orientation.signs 9 0x7364634021306072703232b0b370b2707640))).map Grid.toRows)
private def box20987_14_gram13_run0 : Option (Grid 12) := box20987_14_gram13_run0Rows.map Grid.ofRows
private theorem box20987_14_gram13_run0_eq : (box20987_14_gram9_right.bind (run row20987Orientation.signs 9 0x7364634021306072703232b0b370b2707640)) = box20987_14_gram13_run0 := by decide +kernel

private theorem box20987_14_gram13_run : box20987_14_gram9_right.bind (run row20987Orientation.signs 9 0x7364634021306072703232b0b370b2707640) = box20987_14_gram13_run0 :=
  box20987_14_gram13_run0_eq

private def box20987_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram13_run0 0 0 0 11 (59330820551317) false).map Grid.toRows)
private def box20987_14_gram13_left : Option (Grid 12) := box20987_14_gram13_leftRows.map Grid.ofRows
private theorem box20987_14_gram13_left_eq : splitChild? row20987Orientation.signs box20987_14_gram13_run0 0 0 0 11 (59330820551317) false = box20987_14_gram13_left := by decide +kernel

private def box20987_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram13_run0 0 0 0 11 (59330820551317) true).map Grid.toRows)
private def box20987_14_gram13_right : Option (Grid 12) := box20987_14_gram13_rightRows.map Grid.ofRows
private theorem box20987_14_gram13_right_eq : splitChild? row20987Orientation.signs box20987_14_gram13_run0 0 0 0 11 (59330820551317) true = box20987_14_gram13_right := by decide +kernel

private def box20987_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram13_left.bind (run row20987Orientation.signs 32 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b42173b532853275327132703297b194b1987182b032b0b470b370b2707140b130213097b591b5917587b382b380b3b53275327132703232b0b370b270b430b130))).map Grid.toRows)
private def box20987_14_gram14_run0 : Option (Grid 12) := box20987_14_gram14_run0Rows.map Grid.ofRows
private theorem box20987_14_gram14_run0_eq : (box20987_14_gram13_left.bind (run row20987Orientation.signs 32 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b42173b532853275327132703297b194b1987182b032b0b470b370b2707140b130213097b591b5917587b382b380b3b53275327132703232b0b370b270b430b130)) = box20987_14_gram14_run0 := by decide +kernel

private def box20987_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram14_run0.bind (run row20987Orientation.signs 32 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b4))).map Grid.toRows)
private def box20987_14_gram14_run32 : Option (Grid 12) := box20987_14_gram14_run32Rows.map Grid.ofRows
private theorem box20987_14_gram14_run32_eq : (box20987_14_gram14_run0.bind (run row20987Orientation.signs 32 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b4)) = box20987_14_gram14_run32 := by decide +kernel

private def box20987_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram14_run32.bind (run row20987Orientation.signs 15 0x86a996a898a696b0b6909840864086a996a890b79475907597b384538043))).map Grid.toRows)
private def box20987_14_gram14_run64 : Option (Grid 12) := box20987_14_gram14_run64Rows.map Grid.ofRows
private theorem box20987_14_gram14_run64_eq : (box20987_14_gram14_run32.bind (run row20987Orientation.signs 15 0x86a996a898a696b0b6909840864086a996a890b79475907597b384538043)) = box20987_14_gram14_run64 := by decide +kernel

private theorem box20987_14_gram14_run : box20987_14_gram13_left.bind (run row20987Orientation.signs 79 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b42173b532853275327132703297b194b1987182b032b0b470b370b2707140b130213097b591b5917587b382b380b3b53275327132703232b0b370b270b430b130) = box20987_14_gram14_run64 :=
  run_from_eq row20987Orientation.signs 32 47 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b42173b532853275327132703297b194b1987182b032b0b470b370b2707140b130213097b591b5917587b382b380b3b53275327132703232b0b370b270b430b130 box20987_14_gram14_run0_eq (run_from_eq row20987Orientation.signs 32 15 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b4 box20987_14_gram14_run32_eq (box20987_14_gram14_run64_eq))

def box20987_14_gram14 : Tree 12 := .close 79 0x86a996a898a696b0b6909840864086a996a890b79475907597b3845380438672548198b096b094b082b0b640864085b990b7b59798759375907597b38073875384538253541085b9b5979875937597b393719051502185b993b891b593b42173b532853275327132703297b194b1987182b032b0b470b370b2707140b130213097b591b5917587b382b380b3b53275327132703232b0b370b270b430b130
private theorem box20987_14_gram14_checked : box20987_14_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram14_run (by decide +kernel)

private def box20987_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram13_right.bind (run row20987Orientation.signs 15 0x97b191b59175b5327132b270b130213087b37532703232b0b370b2707140))).map Grid.toRows)
private def box20987_14_gram15_run0 : Option (Grid 12) := box20987_14_gram15_run0Rows.map Grid.ofRows
private theorem box20987_14_gram15_run0_eq : (box20987_14_gram13_right.bind (run row20987Orientation.signs 15 0x97b191b59175b5327132b270b130213087b37532703232b0b370b2707140)) = box20987_14_gram15_run0 := by decide +kernel

private theorem box20987_14_gram15_run : box20987_14_gram13_right.bind (run row20987Orientation.signs 15 0x97b191b59175b5327132b270b130213087b37532703232b0b370b2707140) = box20987_14_gram15_run0 :=
  box20987_14_gram15_run0_eq

private def box20987_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram15_run0 0 0 0 7 (114488994716499) false).map Grid.toRows)
private def box20987_14_gram15_left : Option (Grid 12) := box20987_14_gram15_leftRows.map Grid.ofRows
private theorem box20987_14_gram15_left_eq : splitChild? row20987Orientation.signs box20987_14_gram15_run0 0 0 0 7 (114488994716499) false = box20987_14_gram15_left := by decide +kernel

private def box20987_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_14_gram15_run0 0 0 0 7 (114488994716499) true).map Grid.toRows)
private def box20987_14_gram15_right : Option (Grid 12) := box20987_14_gram15_rightRows.map Grid.ofRows
private theorem box20987_14_gram15_right_eq : splitChild? row20987Orientation.signs box20987_14_gram15_run0 0 0 0 7 (114488994716499) true = box20987_14_gram15_right := by decide +kernel

private def box20987_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram15_left.bind (run row20987Orientation.signs 32 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532987154719371934182b0b6707640b3406340614085b993b897b591b5917580b3b573827380736072b532753294b19871537132b0b470b370b270764073407140))).map Grid.toRows)
private def box20987_14_gram16_run0 : Option (Grid 12) := box20987_14_gram16_run0Rows.map Grid.ofRows
private theorem box20987_14_gram16_run0_eq : (box20987_14_gram15_left.bind (run row20987Orientation.signs 32 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532987154719371934182b0b6707640b3406340614085b993b897b591b5917580b3b573827380736072b532753294b19871537132b0b470b370b270764073407140)) = box20987_14_gram16_run0 := by decide +kernel

private def box20987_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram16_run0.bind (run row20987Orientation.signs 32 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532))).map Grid.toRows)
private def box20987_14_gram16_run32 : Option (Grid 12) := box20987_14_gram16_run32Rows.map Grid.ofRows
private theorem box20987_14_gram16_run32_eq : (box20987_14_gram16_run0.bind (run row20987Orientation.signs 32 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532)) = box20987_14_gram16_run32 := by decide +kernel

private def box20987_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram16_run32.bind (run row20987Orientation.signs 26 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b3))).map Grid.toRows)
private def box20987_14_gram16_run64 : Option (Grid 12) := box20987_14_gram16_run64Rows.map Grid.ofRows
private theorem box20987_14_gram16_run64_eq : (box20987_14_gram16_run32.bind (run row20987Orientation.signs 26 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b3)) = box20987_14_gram16_run64 := by decide +kernel

private theorem box20987_14_gram16_run : box20987_14_gram15_left.bind (run row20987Orientation.signs 90 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532987154719371934182b0b6707640b3406340614085b993b897b591b5917580b3b573827380736072b532753294b19871537132b0b470b370b270764073407140) = box20987_14_gram16_run64 :=
  run_from_eq row20987Orientation.signs 32 58 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532987154719371934182b0b6707640b3406340614085b993b897b591b5917580b3b573827380736072b532753294b19871537132b0b470b370b270764073407140 box20987_14_gram16_run0_eq (run_from_eq row20987Orientation.signs 32 26 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532 box20987_14_gram16_run32_eq (box20987_14_gram16_run64_eq))

def box20987_14_gram16 : Tree 12 := .close 90 0x70a6a076a795a075a76497b3a583a083a463b3828532753282b07640634085b9a3b953b993a880b7a4859875a3759375736497b387b3b593a7838573ba63875384538253607275325371a76176406340a5b985b9a1b993b8b5979875937591757364a16497b387b380b3b273ba63a46360728532987154719371934182b0b6707640b3406340614085b993b897b591b5917580b3b573827380736072b532753294b19871537132b0b470b370b270764073407140
private theorem box20987_14_gram16_checked : box20987_14_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_14_gram16_run (by decide +kernel)

private def box20987_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram15_right.bind (run row20987Orientation.signs 32 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b53275327132857154719371537190517140213085b993b893b697b591b592759175b67480b38273b53275327032987184b032b0b670b470b370b270764071407320))).map Grid.toRows)
private def box20987_14_gram17_run0 : Option (Grid 12) := box20987_14_gram17_run0Rows.map Grid.ofRows
private theorem box20987_14_gram17_run0_eq : (box20987_14_gram15_right.bind (run row20987Orientation.signs 32 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b53275327132857154719371537190517140213085b993b893b697b591b592759175b67480b38273b53275327032987184b032b0b670b470b370b270764071407320)) = box20987_14_gram17_run0 := by decide +kernel

private def box20987_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram17_run0.bind (run row20987Orientation.signs 32 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b532))).map Grid.toRows)
private def box20987_14_gram17_run32 : Option (Grid 12) := box20987_14_gram17_run32Rows.map Grid.ofRows
private theorem box20987_14_gram17_run32_eq : (box20987_14_gram17_run0.bind (run row20987Orientation.signs 32 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b532)) = box20987_14_gram17_run32 := by decide +kernel

private def box20987_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_14_gram17_run32.bind (run row20987Orientation.signs 23 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b798759475))).map Grid.toRows)
private def box20987_14_gram17_run64 : Option (Grid 12) := box20987_14_gram17_run64Rows.map Grid.ofRows
private theorem box20987_14_gram17_run64_eq : (box20987_14_gram17_run32.bind (run row20987Orientation.signs 23 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b798759475)) = box20987_14_gram17_run64 := by decide +kernel

private theorem box20987_14_gram17_run : box20987_14_gram15_right.bind (run row20987Orientation.signs 87 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b53275327132857154719371537190517140213085b993b893b697b591b592759175b67480b38273b53275327032987184b032b0b670b470b370b270764071407320) = box20987_14_gram17_run64 :=
  run_from_eq row20987Orientation.signs 32 55 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b53275327132857154719371537190517140213085b993b893b697b591b592759175b67480b38273b53275327032987184b032b0b670b470b370b270764071407320 box20987_14_gram17_run0_eq (run_from_eq row20987Orientation.signs 32 23 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b532 box20987_14_gram17_run32_eq (box20987_14_gram17_run64_eq))

def box20987_14_gram17 : Tree 12 := .close 87 0x93a8a39798a6a7959875937597b387b3a573a392b3828672853282b0b2709640864096a894b790b780b7987594759375907597b392b3a783a283867385738753845392538253753254715371a76186406340614085b9a1b980b990b7b59798759375907597b387b384536072b53275327132857154719371537190517140213085b993b893b697b591b592759175b67480b38273b53275327032987184b032b0b670b470b370b270764071407320
private theorem box20987_14_gram17_checked : box20987_14_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box20987_14_gram17_run (by decide +kernel)

def box20987_14_gram15 : Tree 12 := .split 15 0x97b191b59175b5327132b270b130213087b37532703232b0b370b2707140 0 7 (114488994716499) box20987_14_gram16 box20987_14_gram17
private theorem box20987_14_gram15_checked : box20987_14_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram15_run box20987_14_gram15_left_eq box20987_14_gram15_right_eq box20987_14_gram16_checked box20987_14_gram17_checked

def box20987_14_gram13 : Tree 12 := .split 9 0x7364634021306072703232b0b370b2707640 0 11 (59330820551317) box20987_14_gram14 box20987_14_gram15
private theorem box20987_14_gram13_checked : box20987_14_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram13_run box20987_14_gram13_left_eq box20987_14_gram13_right_eq box20987_14_gram14_checked box20987_14_gram15_checked

def box20987_14_gram9 : Tree 12 := .split 1 0xb430 0 7 (104786611511271) box20987_14_gram10 box20987_14_gram13
private theorem box20987_14_gram9_checked : box20987_14_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram9_run box20987_14_gram9_left_eq box20987_14_gram9_right_eq box20987_14_gram10_checked box20987_14_gram13_checked

def box20987_14_gram5 : Tree 12 := .split 2 0x73647640 0 11 (42664315076490) box20987_14_gram6 box20987_14_gram9
private theorem box20987_14_gram5_checked : box20987_14_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram5_run box20987_14_gram5_left_eq box20987_14_gram5_right_eq box20987_14_gram6_checked box20987_14_gram9_checked

def box20987_14_gram3 : Tree 12 := .split 0 0x0 0 7 (80763580617739) box20987_14_gram4 box20987_14_gram5
private theorem box20987_14_gram3_checked : box20987_14_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_14_gram3_run box20987_14_gram3_left_eq box20987_14_gram3_right_eq box20987_14_gram4_checked box20987_14_gram5_checked

def box20987_14_gram1 : Tree 12 := .split 19 0x5410502121303210b07321537032213032102153213032102153321021303210215321303210 0 11 (9331304126836) box20987_14_gram2 box20987_14_gram3
theorem box20987_14_gram1_checked : box20987_14_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_14_gram1_run box20987_14_gram1_left_eq box20987_14_gram1_right_eq box20987_14_gram2_checked box20987_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
