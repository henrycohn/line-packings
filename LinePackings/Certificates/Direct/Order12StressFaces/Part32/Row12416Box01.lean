module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12416 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12416_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12416Pattern row12416Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box12416_1_start : Option (Grid 12) := box12416_1_startRows.map Grid.ofRows
private theorem box12416_1_start_eq : (some (angleStart row12416Pattern row12416Cuts (205265626766245, 206743370393976))) = box12416_1_start := by decide +kernel

private def box12416_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_start.bind (run row12416Orientation.signs 21 0xb4a9ba94b4a9ba94b4a9ba94b4a9ba94b4a9ba71b1722130327092a7b59792a6a27698a461a4b1849354))).map Grid.toRows)
private def box12416_1_gram0_run0 : Option (Grid 12) := box12416_1_gram0_run0Rows.map Grid.ofRows
private theorem box12416_1_gram0_run0_eq : (box12416_1_start.bind (run row12416Orientation.signs 21 0xb4a9ba94b4a9ba94b4a9ba94b4a9ba94b4a9ba71b1722130327092a7b59792a6a27698a461a4b1849354)) = box12416_1_gram0_run0 := by decide +kernel

private theorem box12416_1_gram0_run : box12416_1_start.bind (run row12416Orientation.signs 21 0xb4a9ba94b4a9ba94b4a9ba94b4a9ba94b4a9ba71b1722130327092a7b59792a6a27698a461a4b1849354) = box12416_1_gram0_run0 :=
  box12416_1_gram0_run0_eq

private def box12416_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_1_gram0_run0 0 0 1 5 (100095204721040) false).map Grid.toRows)
private def box12416_1_gram0_left : Option (Grid 12) := box12416_1_gram0_leftRows.map Grid.ofRows
private theorem box12416_1_gram0_left_eq : splitChild? row12416Orientation.signs box12416_1_gram0_run0 0 0 1 5 (100095204721040) false = box12416_1_gram0_left := by decide +kernel

private def box12416_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_1_gram0_run0 0 0 1 5 (100095204721040) true).map Grid.toRows)
private def box12416_1_gram0_right : Option (Grid 12) := box12416_1_gram0_rightRows.map Grid.ofRows
private theorem box12416_1_gram0_right_eq : splitChild? row12416Orientation.signs box12416_1_gram0_run0 0 0 1 5 (100095204721040) true = box12416_1_gram0_right := by decide +kernel

private def box12416_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram0_left.bind (run row12416Orientation.signs 32 0xb4a943a87153b17251a4ba94a154ba71a571a351a5417153b17232702130b4a951a4ba94a1547053ba71a571503132707153b4a951a4a571715351a4ba71a57171537053b17251a4a571715351a4a5715031))).map Grid.toRows)
private def box12416_1_gram1_run0 : Option (Grid 12) := box12416_1_gram1_run0Rows.map Grid.ofRows
private theorem box12416_1_gram1_run0_eq : (box12416_1_gram0_left.bind (run row12416Orientation.signs 32 0xb4a943a87153b17251a4ba94a154ba71a571a351a5417153b17232702130b4a951a4ba94a1547053ba71a571503132707153b4a951a4a571715351a4ba71a57171537053b17251a4a571715351a4a5715031)) = box12416_1_gram1_run0 := by decide +kernel

private def box12416_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram1_run0.bind (run row12416Orientation.signs 9 0xb4a943a87153b17251a4ba94a154ba71a571))).map Grid.toRows)
private def box12416_1_gram1_run32 : Option (Grid 12) := box12416_1_gram1_run32Rows.map Grid.ofRows
private theorem box12416_1_gram1_run32_eq : (box12416_1_gram1_run0.bind (run row12416Orientation.signs 9 0xb4a943a87153b17251a4ba94a154ba71a571)) = box12416_1_gram1_run32 := by decide +kernel

private theorem box12416_1_gram1_run : box12416_1_gram0_left.bind (run row12416Orientation.signs 41 0xb4a943a87153b17251a4ba94a154ba71a571a351a5417153b17232702130b4a951a4ba94a1547053ba71a571503132707153b4a951a4a571715351a4ba71a57171537053b17251a4a571715351a4a5715031) = box12416_1_gram1_run32 :=
  run_from_eq row12416Orientation.signs 32 9 0xb4a943a87153b17251a4ba94a154ba71a571a351a5417153b17232702130b4a951a4ba94a1547053ba71a571503132707153b4a951a4a571715351a4ba71a57171537053b17251a4a571715351a4a5715031 box12416_1_gram1_run0_eq (box12416_1_gram1_run32_eq)

private def box12416_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_1_gram1_run32 0 0 1 5 (69307948580712) false).map Grid.toRows)
private def box12416_1_gram1_left : Option (Grid 12) := box12416_1_gram1_leftRows.map Grid.ofRows
private theorem box12416_1_gram1_left_eq : splitChild? row12416Orientation.signs box12416_1_gram1_run32 0 0 1 5 (69307948580712) false = box12416_1_gram1_left := by decide +kernel

private def box12416_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_1_gram1_run32 0 0 1 5 (69307948580712) true).map Grid.toRows)
private def box12416_1_gram1_right : Option (Grid 12) := box12416_1_gram1_rightRows.map Grid.ofRows
private theorem box12416_1_gram1_right_eq : splitChild? row12416Orientation.signs box12416_1_gram1_run32 0 0 1 5 (69307948580712) true = box12416_1_gram1_right := by decide +kernel

private def box12416_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram1_left.bind (run row12416Orientation.signs 7 0x953193a5a37595a49154a571a541))).map Grid.toRows)
private def box12416_1_gram2_run0 : Option (Grid 12) := box12416_1_gram2_run0Rows.map Grid.ofRows
private theorem box12416_1_gram2_run0_eq : (box12416_1_gram1_left.bind (run row12416Orientation.signs 7 0x953193a5a37595a49154a571a541)) = box12416_1_gram2_run0 := by decide +kernel

private theorem box12416_1_gram2_run : box12416_1_gram1_left.bind (run row12416Orientation.signs 7 0x953193a5a37595a49154a571a541) = box12416_1_gram2_run0 :=
  box12416_1_gram2_run0_eq

def box12416_1_gram2 : Tree 12 := .close 7 0x953193a5a37595a49154a571a541
private theorem box12416_1_gram2_checked : box12416_1_gram2.checkToFrom row12416Orientation.signs (fun _ => false) box12416_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box12416_1_gram2_run (by decide +kernel)

private def box12416_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram1_right.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1ba71a5714351a5414310b4a974a5ba94a154718381538143b172ba71a571b271403121504310b4a991758175ba94a1547153b172ba71a5714051503140312130))).map Grid.toRows)
private def box12416_1_gram3_run0 : Option (Grid 12) := box12416_1_gram3_run0Rows.map Grid.ofRows
private theorem box12416_1_gram3_run0_eq : (box12416_1_gram1_right.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1ba71a5714351a5414310b4a974a5ba94a154718381538143b172ba71a571b271403121504310b4a991758175ba94a1547153b172ba71a5714051503140312130)) = box12416_1_gram3_run0 := by decide +kernel

private def box12416_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram3_run0.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1))).map Grid.toRows)
private def box12416_1_gram3_run32 : Option (Grid 12) := box12416_1_gram3_run32Rows.map Grid.ofRows
private theorem box12416_1_gram3_run32_eq : (box12416_1_gram3_run0.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1)) = box12416_1_gram3_run32 := by decide +kernel

private def box12416_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram3_run32.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4))).map Grid.toRows)
private def box12416_1_gram3_run64 : Option (Grid 12) := box12416_1_gram3_run64Rows.map Grid.ofRows
private theorem box12416_1_gram3_run64_eq : (box12416_1_gram3_run32.bind (run row12416Orientation.signs 32 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4)) = box12416_1_gram3_run64 := by decide +kernel

private def box12416_1_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram3_run64.bind (run row12416Orientation.signs 4 0xb0767095768586b4))).map Grid.toRows)
private def box12416_1_gram3_run96 : Option (Grid 12) := box12416_1_gram3_run96Rows.map Grid.ofRows
private theorem box12416_1_gram3_run96_eq : (box12416_1_gram3_run64.bind (run row12416Orientation.signs 4 0xb0767095768586b4)) = box12416_1_gram3_run96 := by decide +kernel

private theorem box12416_1_gram3_run : box12416_1_gram1_right.bind (run row12416Orientation.signs 100 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1ba71a5714351a5414310b4a974a5ba94a154718381538143b172ba71a571b271403121504310b4a991758175ba94a1547153b172ba71a5714051503140312130) = box12416_1_gram3_run96 :=
  run_from_eq row12416Orientation.signs 32 68 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1ba71a5714351a5414310b4a974a5ba94a154718381538143b172ba71a571b271403121504310b4a991758175ba94a1547153b172ba71a5714051503140312130 box12416_1_gram3_run0_eq (run_from_eq row12416Orientation.signs 32 36 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1 box12416_1_gram3_run32_eq (run_from_eq row12416Orientation.signs 32 4 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4 box12416_1_gram3_run64_eq (box12416_1_gram3_run96_eq)))

def box12416_1_gram3 : Tree 12 := .close 100 0xb0767095768586b495a4b084608486737063905380536372b06250629052605276a165a1a571a541903165212130652061203210b4a961a892b721b7b297b19792a686b463b495a4ba94ba84b384b1846084a15471838143b172a871a571a27192719351a5418031403196bab4a98475937586b495a463a491a4ba94a154718384537453814386a1ba71a5714351a5414310b4a974a5ba94a154718381538143b172ba71a571b271403121504310b4a991758175ba94a1547153b172ba71a5714051503140312130
private theorem box12416_1_gram3_checked : box12416_1_gram3.checkToFrom row12416Orientation.signs (fun _ => false) box12416_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12416_1_gram3_run (by decide +kernel)

def box12416_1_gram1 : Tree 12 := .split 41 0xb4a943a87153b17251a4ba94a154ba71a571a351a5417153b17232702130b4a951a4ba94a1547053ba71a571503132707153b4a951a4a571715351a4ba71a57171537053b17251a4a571715351a4a5715031 1 5 (69307948580712) box12416_1_gram2 box12416_1_gram3
private theorem box12416_1_gram1_checked : box12416_1_gram1.checkToFrom row12416Orientation.signs (fun _ => false) box12416_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12416_1_gram1_run box12416_1_gram1_left_eq box12416_1_gram1_right_eq box12416_1_gram2_checked box12416_1_gram3_checked

private def box12416_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram0_right.bind (run row12416Orientation.signs 32 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210b4a9b2977285ba94b1848253b17291725132ba71927121303210b4a992a8b2857285ba94b1848253b1724381ba71b271827121303210b4a9ba94b18481532153))).map Grid.toRows)
private def box12416_1_gram4_run0 : Option (Grid 12) := box12416_1_gram4_run0Rows.map Grid.ofRows
private theorem box12416_1_gram4_run0_eq : (box12416_1_gram0_right.bind (run row12416Orientation.signs 32 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210b4a9b2977285ba94b1848253b17291725132ba71927121303210b4a992a8b2857285ba94b1848253b1724381ba71b271827121303210b4a9ba94b18481532153)) = box12416_1_gram4_run0 := by decide +kernel

private def box12416_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram4_run0.bind (run row12416Orientation.signs 32 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210))).map Grid.toRows)
private def box12416_1_gram4_run32 : Option (Grid 12) := box12416_1_gram4_run32Rows.map Grid.ofRows
private theorem box12416_1_gram4_run32_eq : (box12416_1_gram4_run0.bind (run row12416Orientation.signs 32 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210)) = box12416_1_gram4_run32 := by decide +kernel

private def box12416_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_1_gram4_run32.bind (run row12416Orientation.signs 22 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284))).map Grid.toRows)
private def box12416_1_gram4_run64 : Option (Grid 12) := box12416_1_gram4_run64Rows.map Grid.ofRows
private theorem box12416_1_gram4_run64_eq : (box12416_1_gram4_run32.bind (run row12416Orientation.signs 22 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284)) = box12416_1_gram4_run64 := by decide +kernel

private theorem box12416_1_gram4_run : box12416_1_gram0_right.bind (run row12416Orientation.signs 86 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210b4a9b2977285ba94b1848253b17291725132ba71927121303210b4a992a8b2857285ba94b1848253b1724381ba71b271827121303210b4a9ba94b18481532153) = box12416_1_gram4_run64 :=
  run_from_eq row12416Orientation.signs 32 54 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210b4a9b2977285ba94b1848253b17291725132ba71927121303210b4a992a8b2857285ba94b1848253b1724381ba71b271827121303210b4a9ba94b18481532153 box12416_1_gram4_run0_eq (run_from_eq row12416Orientation.signs 32 22 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210 box12416_1_gram4_run32_eq (box12416_1_gram4_run64_eq))

def box12416_1_gram4 : Tree 12 := .close 86 0x32a663b4a294b38463844253a3729241a321432121303210b4a992b791b7b197a2b642b672858475ba94b284b1842154745382534253b1727432ba71432121303210b4a991b742b6ba94b18421544253ba71432121303210b4a942b6ba94b1846372b172ba71425121303210b4a9b2977285ba94b1848253b17291725132ba71927121303210b4a992a8b2857285ba94b1848253b1724381ba71b271827121303210b4a9ba94b18481532153
private theorem box12416_1_gram4_checked : box12416_1_gram4.checkToFrom row12416Orientation.signs (fun _ => false) box12416_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12416_1_gram4_run (by decide +kernel)

def box12416_1_gram0 : Tree 12 := .split 21 0xb4a9ba94b4a9ba94b4a9ba94b4a9ba94b4a9ba71b1722130327092a7b59792a6a27698a461a4b1849354 1 5 (100095204721040) box12416_1_gram1 box12416_1_gram4
private theorem box12416_1_gram0_checked : box12416_1_gram0.checkToFrom row12416Orientation.signs (fun _ => false) box12416_1_start = true :=
  Tree.checkToFrom_split_eq box12416_1_gram0_run box12416_1_gram0_left_eq box12416_1_gram0_right_eq box12416_1_gram1_checked box12416_1_gram4_checked

def box12416_1 : CoherenceTree 12 := .box box12416_1_gram0

theorem box12416_1_checked : box12416_1.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12416Pattern) (s := row12416Orientation.signs) (cuts := row12416Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box12416_1_gram0)
    box12416_1_start_eq box12416_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
