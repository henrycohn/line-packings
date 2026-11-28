module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27973_7_start : Option (Grid 12) := box27973_7_startRows.map Grid.ofRows
private theorem box27973_7_start_eq : (some (angleStart row27973Pattern row27973Cuts (206743370393976, 207112806300908))) = box27973_7_start := by decide +kernel

private def box27973_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_start.bind (run row27973Orientation.signs 4 0x3210526386537653))).map Grid.toRows)
private def box27973_7_gram0_run0 : Option (Grid 12) := box27973_7_gram0_run0Rows.map Grid.ofRows
private theorem box27973_7_gram0_run0_eq : (box27973_7_start.bind (run row27973Orientation.signs 4 0x3210526386537653)) = box27973_7_gram0_run0 := by decide +kernel

private theorem box27973_7_gram0_run : box27973_7_start.bind (run row27973Orientation.signs 4 0x3210526386537653) = box27973_7_gram0_run0 :=
  box27973_7_gram0_run0_eq

private def box27973_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram0_run0 0 0 1 9 (115467011413866) false).map Grid.toRows)
private def box27973_7_gram0_left : Option (Grid 12) := box27973_7_gram0_leftRows.map Grid.ofRows
private theorem box27973_7_gram0_left_eq : splitChild? row27973Orientation.signs box27973_7_gram0_run0 0 0 1 9 (115467011413866) false = box27973_7_gram0_left := by decide +kernel

private def box27973_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram0_run0 0 0 1 9 (115467011413866) true).map Grid.toRows)
private def box27973_7_gram0_right : Option (Grid 12) := box27973_7_gram0_rightRows.map Grid.ofRows
private theorem box27973_7_gram0_right_eq : splitChild? row27973Orientation.signs box27973_7_gram0_run0 0 0 1 9 (115467011413866) true = box27973_7_gram0_right := by decide +kernel

private def box27973_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram0_left.bind (run row27973Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27973_7_gram1_run0 : Option (Grid 12) := box27973_7_gram1_run0Rows.map Grid.ofRows
private theorem box27973_7_gram1_run0_eq : (box27973_7_gram0_left.bind (run row27973Orientation.signs 1 0x9541)) = box27973_7_gram1_run0 := by decide +kernel

private theorem box27973_7_gram1_run : box27973_7_gram0_left.bind (run row27973Orientation.signs 1 0x9541) = box27973_7_gram1_run0 :=
  box27973_7_gram1_run0_eq

private def box27973_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram1_run0 0 0 5 9 (-101473625358761) false).map Grid.toRows)
private def box27973_7_gram1_left : Option (Grid 12) := box27973_7_gram1_leftRows.map Grid.ofRows
private theorem box27973_7_gram1_left_eq : splitChild? row27973Orientation.signs box27973_7_gram1_run0 0 0 5 9 (-101473625358761) false = box27973_7_gram1_left := by decide +kernel

private def box27973_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram1_run0 0 0 5 9 (-101473625358761) true).map Grid.toRows)
private def box27973_7_gram1_right : Option (Grid 12) := box27973_7_gram1_rightRows.map Grid.ofRows
private theorem box27973_7_gram1_right_eq : splitChild? row27973Orientation.signs box27973_7_gram1_run0 0 0 5 9 (-101473625358761) true = box27973_7_gram1_right := by decide +kernel

private def box27973_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram1_left.bind (run row27973Orientation.signs 32 0x75962154975376325241213032107596215497537342763252412154435273425241213032102154435252412130321021545241213032102130321021303210213032102154529692409465))).map Grid.toRows)
private def box27973_7_gram2_run0 : Option (Grid 12) := box27973_7_gram2_run0Rows.map Grid.ofRows
private theorem box27973_7_gram2_run0_eq : (box27973_7_gram1_left.bind (run row27973Orientation.signs 32 0x75962154975376325241213032107596215497537342763252412154435273425241213032102154435252412130321021545241213032102130321021303210213032102154529692409465)) = box27973_7_gram2_run0 := by decide +kernel

private def box27973_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram2_run0.bind (run row27973Orientation.signs 6 0x759621549753763252412130))).map Grid.toRows)
private def box27973_7_gram2_run32 : Option (Grid 12) := box27973_7_gram2_run32Rows.map Grid.ofRows
private theorem box27973_7_gram2_run32_eq : (box27973_7_gram2_run0.bind (run row27973Orientation.signs 6 0x759621549753763252412130)) = box27973_7_gram2_run32 := by decide +kernel

private theorem box27973_7_gram2_run : box27973_7_gram1_left.bind (run row27973Orientation.signs 38 0x75962154975376325241213032107596215497537342763252412154435273425241213032102154435252412130321021545241213032102130321021303210213032102154529692409465) = box27973_7_gram2_run32 :=
  run_from_eq row27973Orientation.signs 32 6 0x75962154975376325241213032107596215497537342763252412154435273425241213032102154435252412130321021545241213032102130321021303210213032102154529692409465 box27973_7_gram2_run0_eq (box27973_7_gram2_run32_eq)

private def box27973_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram2_run32 0 0 1 9 (71010625505894) false).map Grid.toRows)
private def box27973_7_gram2_left : Option (Grid 12) := box27973_7_gram2_leftRows.map Grid.ofRows
private theorem box27973_7_gram2_left_eq : splitChild? row27973Orientation.signs box27973_7_gram2_run32 0 0 1 9 (71010625505894) false = box27973_7_gram2_left := by decide +kernel

private def box27973_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram2_run32 0 0 1 9 (71010625505894) true).map Grid.toRows)
private def box27973_7_gram2_right : Option (Grid 12) := box27973_7_gram2_rightRows.map Grid.ofRows
private theorem box27973_7_gram2_right_eq : splitChild? row27973Orientation.signs box27973_7_gram2_run32 0 0 1 9 (71010625505894) true = box27973_7_gram2_right := by decide +kernel

private def box27973_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram2_left.bind (run row27973Orientation.signs 32 0x4086847686b5b6956094867485749083b6736042763284914091b781738194519541983190318031321085b9b398759621548193958391839753763298b1739180915241983121303210))).map Grid.toRows)
private def box27973_7_gram3_run0 : Option (Grid 12) := box27973_7_gram3_run0Rows.map Grid.ofRows
private theorem box27973_7_gram3_run0_eq : (box27973_7_gram2_left.bind (run row27973Orientation.signs 32 0x4086847686b5b6956094867485749083b6736042763284914091b781738194519541983190318031321085b9b398759621548193958391839753763298b1739180915241983121303210)) = box27973_7_gram3_run0 := by decide +kernel

private def box27973_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram3_run0.bind (run row27973Orientation.signs 5 0x4086847686b5b6956094))).map Grid.toRows)
private def box27973_7_gram3_run32 : Option (Grid 12) := box27973_7_gram3_run32Rows.map Grid.ofRows
private theorem box27973_7_gram3_run32_eq : (box27973_7_gram3_run0.bind (run row27973Orientation.signs 5 0x4086847686b5b6956094)) = box27973_7_gram3_run32 := by decide +kernel

private theorem box27973_7_gram3_run : box27973_7_gram2_left.bind (run row27973Orientation.signs 37 0x4086847686b5b6956094867485749083b6736042763284914091b781738194519541983190318031321085b9b398759621548193958391839753763298b1739180915241983121303210) = box27973_7_gram3_run32 :=
  run_from_eq row27973Orientation.signs 32 5 0x4086847686b5b6956094867485749083b6736042763284914091b781738194519541983190318031321085b9b398759621548193958391839753763298b1739180915241983121303210 box27973_7_gram3_run0_eq (box27973_7_gram3_run32_eq)

def box27973_7_gram3 : Tree 12 := .close 37 0x4086847686b5b6956094867485749083b6736042763284914091b781738194519541983190318031321085b9b398759621548193958391839753763298b1739180915241983121303210
private theorem box27973_7_gram3_checked : box27973_7_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_7_gram3_run (by decide +kernel)

private def box27973_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram2_right.bind (run row27973Orientation.signs 14 0x51424251524121303210529692402130321021544091945152419031))).map Grid.toRows)
private def box27973_7_gram4_run0 : Option (Grid 12) := box27973_7_gram4_run0Rows.map Grid.ofRows
private theorem box27973_7_gram4_run0_eq : (box27973_7_gram2_right.bind (run row27973Orientation.signs 14 0x51424251524121303210529692402130321021544091945152419031)) = box27973_7_gram4_run0 := by decide +kernel

private theorem box27973_7_gram4_run : box27973_7_gram2_right.bind (run row27973Orientation.signs 14 0x51424251524121303210529692402130321021544091945152419031) = box27973_7_gram4_run0 :=
  box27973_7_gram4_run0_eq

def box27973_7_gram4 : Tree 12 := .close 14 0x51424251524121303210529692402130321021544091945152419031
private theorem box27973_7_gram4_checked : box27973_7_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27973_7_gram4_run (by decide +kernel)

def box27973_7_gram2 : Tree 12 := .split 38 0x75962154975376325241213032107596215497537342763252412154435273425241213032102154435252412130321021545241213032102130321021303210213032102154529692409465 1 9 (71010625505894) box27973_7_gram3 box27973_7_gram4
private theorem box27973_7_gram2_checked : box27973_7_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_7_gram2_run box27973_7_gram2_left_eq box27973_7_gram2_right_eq box27973_7_gram3_checked box27973_7_gram4_checked

private def box27973_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_7_gram5_run0 : Option (Grid 12) := box27973_7_gram5_run0Rows.map Grid.ofRows
private theorem box27973_7_gram5_run0_eq : (box27973_7_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_7_gram5_run0 := by decide +kernel

private theorem box27973_7_gram5_run : box27973_7_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_7_gram5_run0 :=
  box27973_7_gram5_run0_eq

private def box27973_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram5_run0 0 0 1 9 (71010625505894) false).map Grid.toRows)
private def box27973_7_gram5_left : Option (Grid 12) := box27973_7_gram5_leftRows.map Grid.ofRows
private theorem box27973_7_gram5_left_eq : splitChild? row27973Orientation.signs box27973_7_gram5_run0 0 0 1 9 (71010625505894) false = box27973_7_gram5_left := by decide +kernel

private def box27973_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram5_run0 0 0 1 9 (71010625505894) true).map Grid.toRows)
private def box27973_7_gram5_right : Option (Grid 12) := box27973_7_gram5_rightRows.map Grid.ofRows
private theorem box27973_7_gram5_right_eq : splitChild? row27973Orientation.signs box27973_7_gram5_run0 0 0 1 9 (71010625505894) true = box27973_7_gram5_right := by decide +kernel

private def box27973_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram5_left.bind (run row27973Orientation.signs 24 0x30b8b398b098b096b0659083608386536042859150914091945198319031803186b994a78193918398b1809198319731))).map Grid.toRows)
private def box27973_7_gram6_run0 : Option (Grid 12) := box27973_7_gram6_run0Rows.map Grid.ofRows
private theorem box27973_7_gram6_run0_eq : (box27973_7_gram5_left.bind (run row27973Orientation.signs 24 0x30b8b398b098b096b0659083608386536042859150914091945198319031803186b994a78193918398b1809198319731)) = box27973_7_gram6_run0 := by decide +kernel

private theorem box27973_7_gram6_run : box27973_7_gram5_left.bind (run row27973Orientation.signs 24 0x30b8b398b098b096b0659083608386536042859150914091945198319031803186b994a78193918398b1809198319731) = box27973_7_gram6_run0 :=
  box27973_7_gram6_run0_eq

def box27973_7_gram6 : Tree 12 := .close 24 0x30b8b398b098b096b0659083608386536042859150914091945198319031803186b994a78193918398b1809198319731
private theorem box27973_7_gram6_checked : box27973_7_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27973_7_gram6_run (by decide +kernel)

private theorem box27973_7_gram7_run : box27973_7_gram5_right.bind (run row27973Orientation.signs 0 0x0) = box27973_7_gram5_right :=
  run_from_zero row27973Orientation.signs 0 box27973_7_gram5_right

private def box27973_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram5_right 0 0 5 9 (-61852329878427) false).map Grid.toRows)
private def box27973_7_gram7_left : Option (Grid 12) := box27973_7_gram7_leftRows.map Grid.ofRows
private theorem box27973_7_gram7_left_eq : splitChild? row27973Orientation.signs box27973_7_gram5_right 0 0 5 9 (-61852329878427) false = box27973_7_gram7_left := by decide +kernel

private def box27973_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram5_right 0 0 5 9 (-61852329878427) true).map Grid.toRows)
private def box27973_7_gram7_right : Option (Grid 12) := box27973_7_gram7_rightRows.map Grid.ofRows
private theorem box27973_7_gram7_right_eq : splitChild? row27973Orientation.signs box27973_7_gram5_right 0 0 5 9 (-61852329878427) true = box27973_7_gram7_right := by decide +kernel

private def box27973_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram7_left.bind (run row27973Orientation.signs 2 0xb365b695))).map Grid.toRows)
private def box27973_7_gram8_run0 : Option (Grid 12) := box27973_7_gram8_run0Rows.map Grid.ofRows
private theorem box27973_7_gram8_run0_eq : (box27973_7_gram7_left.bind (run row27973Orientation.signs 2 0xb365b695)) = box27973_7_gram8_run0 := by decide +kernel

private theorem box27973_7_gram8_run : box27973_7_gram7_left.bind (run row27973Orientation.signs 2 0xb365b695) = box27973_7_gram8_run0 :=
  box27973_7_gram8_run0_eq

private def box27973_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram8_run0 0 0 1 9 (93238818459880) false).map Grid.toRows)
private def box27973_7_gram8_left : Option (Grid 12) := box27973_7_gram8_leftRows.map Grid.ofRows
private theorem box27973_7_gram8_left_eq : splitChild? row27973Orientation.signs box27973_7_gram8_run0 0 0 1 9 (93238818459880) false = box27973_7_gram8_left := by decide +kernel

private def box27973_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram8_run0 0 0 1 9 (93238818459880) true).map Grid.toRows)
private def box27973_7_gram8_right : Option (Grid 12) := box27973_7_gram8_rightRows.map Grid.ofRows
private theorem box27973_7_gram8_right_eq : splitChild? row27973Orientation.signs box27973_7_gram8_run0 0 0 1 9 (93238818459880) true = box27973_7_gram8_right := by decide +kernel

private def box27973_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram8_left.bind (run row27973Orientation.signs 32 0x514221303210529692652154526342515241532121309210321021544251524121303210215442515241213032102154213052969260325092405240529660424091945092405096604250914091946060b950b9b096b09160b9b08380918193604298b1b091409194519031))).map Grid.toRows)
private def box27973_7_gram9_run0 : Option (Grid 12) := box27973_7_gram9_run0Rows.map Grid.ofRows
private theorem box27973_7_gram9_run0_eq : (box27973_7_gram8_left.bind (run row27973Orientation.signs 32 0x514221303210529692652154526342515241532121309210321021544251524121303210215442515241213032102154213052969260325092405240529660424091945092405096604250914091946060b950b9b096b09160b9b08380918193604298b1b091409194519031)) = box27973_7_gram9_run0 := by decide +kernel

private def box27973_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram9_run0.bind (run row27973Orientation.signs 22 0x5142213032105296926521545263425152415321213092103210215442515241213032102154425152412130))).map Grid.toRows)
private def box27973_7_gram9_run32 : Option (Grid 12) := box27973_7_gram9_run32Rows.map Grid.ofRows
private theorem box27973_7_gram9_run32_eq : (box27973_7_gram9_run0.bind (run row27973Orientation.signs 22 0x5142213032105296926521545263425152415321213092103210215442515241213032102154425152412130)) = box27973_7_gram9_run32 := by decide +kernel

private theorem box27973_7_gram9_run : box27973_7_gram8_left.bind (run row27973Orientation.signs 54 0x514221303210529692652154526342515241532121309210321021544251524121303210215442515241213032102154213052969260325092405240529660424091945092405096604250914091946060b950b9b096b09160b9b08380918193604298b1b091409194519031) = box27973_7_gram9_run32 :=
  run_from_eq row27973Orientation.signs 32 22 0x514221303210529692652154526342515241532121309210321021544251524121303210215442515241213032102154213052969260325092405240529660424091945092405096604250914091946060b950b9b096b09160b9b08380918193604298b1b091409194519031 box27973_7_gram9_run0_eq (box27973_7_gram9_run32_eq)

def box27973_7_gram9 : Tree 12 := .close 54 0x514221303210529692652154526342515241532121309210321021544251524121303210215442515241213032102154213052969260325092405240529660424091945092405096604250914091946060b950b9b096b09160b9b08380918193604298b1b091409194519031
private theorem box27973_7_gram9_checked : box27973_7_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27973_7_gram9_run (by decide +kernel)

private def box27973_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram8_right.bind (run row27973Orientation.signs 32 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b952962154524343526042b0914091946092402130321060b95296b0652154524350629460924032402130529660424091946092403240604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_7_gram10_run0 : Option (Grid 12) := box27973_7_gram10_run0Rows.map Grid.ofRows
private theorem box27973_7_gram10_run0_eq : (box27973_7_gram8_right.bind (run row27973Orientation.signs 32 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b952962154524343526042b0914091946092402130321060b95296b0652154524350629460924032402130529660424091946092403240604360424391b0915091409194519031)) = box27973_7_gram10_run0 := by decide +kernel

private def box27973_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram10_run0.bind (run row27973Orientation.signs 22 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b9529621545243))).map Grid.toRows)
private def box27973_7_gram10_run32 : Option (Grid 12) := box27973_7_gram10_run32Rows.map Grid.ofRows
private theorem box27973_7_gram10_run32_eq : (box27973_7_gram10_run0.bind (run row27973Orientation.signs 22 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b9529621545243)) = box27973_7_gram10_run32 := by decide +kernel

private theorem box27973_7_gram10_run : box27973_7_gram8_right.bind (run row27973Orientation.signs 54 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b952962154524343526042b0914091946092402130321060b95296b0652154524350629460924032402130529660424091946092403240604360424391b0915091409194519031) = box27973_7_gram10_run32 :=
  run_from_eq row27973Orientation.signs 32 22 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b952962154524343526042b0914091946092402130321060b95296b0652154524350629460924032402130529660424091946092403240604360424391b0915091409194519031 box27973_7_gram10_run0_eq (box27973_7_gram10_run32_eq)

def box27973_7_gram10 : Tree 12 := .close 54 0x43104062435253424091321060b95296b0969265215452434352b690946092602130321060b952962154524343526042b0914091946092402130321060b95296b0652154524350629460924032402130529660424091946092403240604360424391b0915091409194519031
private theorem box27973_7_gram10_checked : box27973_7_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27973_7_gram10_run (by decide +kernel)

def box27973_7_gram8 : Tree 12 := .split 2 0xb365b695 1 9 (93238818459880) box27973_7_gram9 box27973_7_gram10
private theorem box27973_7_gram8_checked : box27973_7_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_7_gram8_run box27973_7_gram8_left_eq box27973_7_gram8_right_eq box27973_7_gram9_checked box27973_7_gram10_checked

private def box27973_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram7_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_7_gram11_run0 : Option (Grid 12) := box27973_7_gram11_run0Rows.map Grid.ofRows
private theorem box27973_7_gram11_run0_eq : (box27973_7_gram7_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_7_gram11_run0 := by decide +kernel

private theorem box27973_7_gram11_run : box27973_7_gram7_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_7_gram11_run0 :=
  box27973_7_gram11_run0_eq

def box27973_7_gram11 : Tree 12 := .close 1 0xb695
private theorem box27973_7_gram11_checked : box27973_7_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27973_7_gram11_run (by decide +kernel)

def box27973_7_gram7 : Tree 12 := .split 0 0x0 5 9 (-61852329878427) box27973_7_gram8 box27973_7_gram11
private theorem box27973_7_gram7_checked : box27973_7_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27973_7_gram7_run box27973_7_gram7_left_eq box27973_7_gram7_right_eq box27973_7_gram8_checked box27973_7_gram11_checked

def box27973_7_gram5 : Tree 12 := .split 1 0xb695 1 9 (71010625505894) box27973_7_gram6 box27973_7_gram7
private theorem box27973_7_gram5_checked : box27973_7_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_7_gram5_run box27973_7_gram5_left_eq box27973_7_gram5_right_eq box27973_7_gram6_checked box27973_7_gram7_checked

def box27973_7_gram1 : Tree 12 := .split 1 0x9541 5 9 (-101473625358761) box27973_7_gram2 box27973_7_gram5
private theorem box27973_7_gram1_checked : box27973_7_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_7_gram1_run box27973_7_gram1_left_eq box27973_7_gram1_right_eq box27973_7_gram2_checked box27973_7_gram5_checked

private theorem box27973_7_gram12_run : box27973_7_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_7_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_7_gram0_right

private def box27973_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram0_right 0 0 5 9 (-69498400016742) false).map Grid.toRows)
private def box27973_7_gram12_left : Option (Grid 12) := box27973_7_gram12_leftRows.map Grid.ofRows
private theorem box27973_7_gram12_left_eq : splitChild? row27973Orientation.signs box27973_7_gram0_right 0 0 5 9 (-69498400016742) false = box27973_7_gram12_left := by decide +kernel

private def box27973_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram0_right 0 0 5 9 (-69498400016742) true).map Grid.toRows)
private def box27973_7_gram12_right : Option (Grid 12) := box27973_7_gram12_rightRows.map Grid.ofRows
private theorem box27973_7_gram12_right_eq : splitChild? row27973Orientation.signs box27973_7_gram0_right 0 0 5 9 (-69498400016742) true = box27973_7_gram12_right := by decide +kernel

private theorem box27973_7_gram13_run : box27973_7_gram12_left.bind (run row27973Orientation.signs 0 0x0) = box27973_7_gram12_left :=
  run_from_zero row27973Orientation.signs 0 box27973_7_gram12_left

private def box27973_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram12_left 0 0 1 9 (144054478268983) false).map Grid.toRows)
private def box27973_7_gram13_left : Option (Grid 12) := box27973_7_gram13_leftRows.map Grid.ofRows
private theorem box27973_7_gram13_left_eq : splitChild? row27973Orientation.signs box27973_7_gram12_left 0 0 1 9 (144054478268983) false = box27973_7_gram13_left := by decide +kernel

private def box27973_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_7_gram12_left 0 0 1 9 (144054478268983) true).map Grid.toRows)
private def box27973_7_gram13_right : Option (Grid 12) := box27973_7_gram13_rightRows.map Grid.ofRows
private theorem box27973_7_gram13_right_eq : splitChild? row27973Orientation.signs box27973_7_gram12_left 0 0 1 9 (144054478268983) true = box27973_7_gram13_right := by decide +kernel

private def box27973_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram13_left.bind (run row27973Orientation.signs 14 0x52102154425352435062435260425296924032404391509194519031))).map Grid.toRows)
private def box27973_7_gram14_run0 : Option (Grid 12) := box27973_7_gram14_run0Rows.map Grid.ofRows
private theorem box27973_7_gram14_run0_eq : (box27973_7_gram13_left.bind (run row27973Orientation.signs 14 0x52102154425352435062435260425296924032404391509194519031)) = box27973_7_gram14_run0 := by decide +kernel

private theorem box27973_7_gram14_run : box27973_7_gram13_left.bind (run row27973Orientation.signs 14 0x52102154425352435062435260425296924032404391509194519031) = box27973_7_gram14_run0 :=
  box27973_7_gram14_run0_eq

def box27973_7_gram14 : Tree 12 := .close 14 0x52102154425352435062435260425296924032404391509194519031
private theorem box27973_7_gram14_checked : box27973_7_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27973_7_gram14_run (by decide +kernel)

private def box27973_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram13_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_7_gram15_run0 : Option (Grid 12) := box27973_7_gram15_run0Rows.map Grid.ofRows
private theorem box27973_7_gram15_run0_eq : (box27973_7_gram13_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_7_gram15_run0 := by decide +kernel

private theorem box27973_7_gram15_run : box27973_7_gram13_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_7_gram15_run0 :=
  box27973_7_gram15_run0_eq

def box27973_7_gram15 : Tree 12 := .close 1 0x9051
private theorem box27973_7_gram15_checked : box27973_7_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27973_7_gram15_run (by decide +kernel)

def box27973_7_gram13 : Tree 12 := .split 0 0x0 1 9 (144054478268983) box27973_7_gram14 box27973_7_gram15
private theorem box27973_7_gram13_checked : box27973_7_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27973_7_gram13_run box27973_7_gram13_left_eq box27973_7_gram13_right_eq box27973_7_gram14_checked box27973_7_gram15_checked

private def box27973_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram12_right.bind (run row27973Orientation.signs 32 0x6043436240626042426140616451642143216130213061953264604360424361324063b995b664b5b695b495b3956195b461436163b995b6b695b3956195b365439195b694b6b695915395b6b695))).map Grid.toRows)
private def box27973_7_gram16_run0 : Option (Grid 12) := box27973_7_gram16_run0Rows.map Grid.ofRows
private theorem box27973_7_gram16_run0_eq : (box27973_7_gram12_right.bind (run row27973Orientation.signs 32 0x6043436240626042426140616451642143216130213061953264604360424361324063b995b664b5b695b495b3956195b461436163b995b6b695b3956195b365439195b694b6b695915395b6b695)) = box27973_7_gram16_run0 := by decide +kernel

private def box27973_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_7_gram16_run0.bind (run row27973Orientation.signs 7 0x6043436240626042426140616451))).map Grid.toRows)
private def box27973_7_gram16_run32 : Option (Grid 12) := box27973_7_gram16_run32Rows.map Grid.ofRows
private theorem box27973_7_gram16_run32_eq : (box27973_7_gram16_run0.bind (run row27973Orientation.signs 7 0x6043436240626042426140616451)) = box27973_7_gram16_run32 := by decide +kernel

private theorem box27973_7_gram16_run : box27973_7_gram12_right.bind (run row27973Orientation.signs 39 0x6043436240626042426140616451642143216130213061953264604360424361324063b995b664b5b695b495b3956195b461436163b995b6b695b3956195b365439195b694b6b695915395b6b695) = box27973_7_gram16_run32 :=
  run_from_eq row27973Orientation.signs 32 7 0x6043436240626042426140616451642143216130213061953264604360424361324063b995b664b5b695b495b3956195b461436163b995b6b695b3956195b365439195b694b6b695915395b6b695 box27973_7_gram16_run0_eq (box27973_7_gram16_run32_eq)

def box27973_7_gram16 : Tree 12 := .close 39 0x6043436240626042426140616451642143216130213061953264604360424361324063b995b664b5b695b495b3956195b461436163b995b6b695b3956195b365439195b694b6b695915395b6b695
private theorem box27973_7_gram16_checked : box27973_7_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27973_7_gram16_run (by decide +kernel)

def box27973_7_gram12 : Tree 12 := .split 0 0x0 5 9 (-69498400016742) box27973_7_gram13 box27973_7_gram16
private theorem box27973_7_gram12_checked : box27973_7_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_7_gram12_run box27973_7_gram12_left_eq box27973_7_gram12_right_eq box27973_7_gram13_checked box27973_7_gram16_checked

def box27973_7_gram0 : Tree 12 := .split 4 0x3210526386537653 1 9 (115467011413866) box27973_7_gram1 box27973_7_gram12
private theorem box27973_7_gram0_checked : box27973_7_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_7_start = true :=
  Tree.checkToFrom_split_eq box27973_7_gram0_run box27973_7_gram0_left_eq box27973_7_gram0_right_eq box27973_7_gram1_checked box27973_7_gram12_checked

def box27973_7 : CoherenceTree 12 := .box box27973_7_gram0

theorem box27973_7_checked : box27973_7.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27973_7_gram0)
    box27973_7_start_eq box27973_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
