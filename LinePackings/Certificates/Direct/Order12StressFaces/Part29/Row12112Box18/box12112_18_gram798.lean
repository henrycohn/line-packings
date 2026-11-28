module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram798_run : box12112_18_gram780_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram780_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram780_right

private def box12112_18_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram780_right 0 0 2 3 (88093790883222) false).map Grid.toRows)
private def box12112_18_gram798_left : Option (Grid 12) := box12112_18_gram798_leftRows.map Grid.ofRows
private theorem box12112_18_gram798_left_eq : splitChild? row12112Orientation.signs box12112_18_gram780_right 0 0 2 3 (88093790883222) false = box12112_18_gram798_left := by decide +kernel

private def box12112_18_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram780_right 0 0 2 3 (88093790883222) true).map Grid.toRows)
private def box12112_18_gram798_right : Option (Grid 12) := box12112_18_gram798_rightRows.map Grid.ofRows
private theorem box12112_18_gram798_right_eq : splitChild? row12112Orientation.signs box12112_18_gram780_right 0 0 2 3 (88093790883222) true = box12112_18_gram798_right := by decide +kernel

private def box12112_18_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram798_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_18_gram799_run0 : Option (Grid 12) := box12112_18_gram799_run0Rows.map Grid.ofRows
private theorem box12112_18_gram799_run0_eq : (box12112_18_gram798_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_18_gram799_run0 := by decide +kernel

private theorem box12112_18_gram799_run : box12112_18_gram798_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_18_gram799_run0 :=
  box12112_18_gram799_run0_eq

private def box12112_18_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram799_run0 0 0 3 6 (159662089699155) false).map Grid.toRows)
private def box12112_18_gram799_left : Option (Grid 12) := box12112_18_gram799_leftRows.map Grid.ofRows
private theorem box12112_18_gram799_left_eq : splitChild? row12112Orientation.signs box12112_18_gram799_run0 0 0 3 6 (159662089699155) false = box12112_18_gram799_left := by decide +kernel

private def box12112_18_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram799_run0 0 0 3 6 (159662089699155) true).map Grid.toRows)
private def box12112_18_gram799_right : Option (Grid 12) := box12112_18_gram799_rightRows.map Grid.ofRows
private theorem box12112_18_gram799_right_eq : splitChild? row12112Orientation.signs box12112_18_gram799_run0 0 0 3 6 (159662089699155) true = box12112_18_gram799_right := by decide +kernel

private def box12112_18_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram799_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b873b263b362b3878673b863b2636130))).map Grid.toRows)
private def box12112_18_gram800_run0 : Option (Grid 12) := box12112_18_gram800_run0Rows.map Grid.ofRows
private theorem box12112_18_gram800_run0_eq : (box12112_18_gram799_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b873b263b362b3878673b863b2636130)) = box12112_18_gram800_run0 := by decide +kernel

private theorem box12112_18_gram800_run : box12112_18_gram799_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b873b263b362b3878673b863b2636130) = box12112_18_gram800_run0 :=
  box12112_18_gram800_run0_eq

private def box12112_18_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram800_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram800_left : Option (Grid 12) := box12112_18_gram800_leftRows.map Grid.ofRows
private theorem box12112_18_gram800_left_eq : splitChild? row12112Orientation.signs box12112_18_gram800_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram800_left := by decide +kernel

private def box12112_18_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram800_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram800_right : Option (Grid 12) := box12112_18_gram800_rightRows.map Grid.ofRows
private theorem box12112_18_gram800_right_eq : splitChild? row12112Orientation.signs box12112_18_gram800_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram800_right := by decide +kernel

private def box12112_18_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram800_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2636582))).map Grid.toRows)
private def box12112_18_gram801_run0 : Option (Grid 12) := box12112_18_gram801_run0Rows.map Grid.ofRows
private theorem box12112_18_gram801_run0_eq : (box12112_18_gram800_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2636582)) = box12112_18_gram801_run0 := by decide +kernel

private theorem box12112_18_gram801_run : box12112_18_gram800_left.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2636582) = box12112_18_gram801_run0 :=
  box12112_18_gram801_run0_eq

private def box12112_18_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram801_run0 0 0 2 3 (55705598872568) false).map Grid.toRows)
private def box12112_18_gram801_left : Option (Grid 12) := box12112_18_gram801_leftRows.map Grid.ofRows
private theorem box12112_18_gram801_left_eq : splitChild? row12112Orientation.signs box12112_18_gram801_run0 0 0 2 3 (55705598872568) false = box12112_18_gram801_left := by decide +kernel

private def box12112_18_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram801_run0 0 0 2 3 (55705598872568) true).map Grid.toRows)
private def box12112_18_gram801_right : Option (Grid 12) := box12112_18_gram801_rightRows.map Grid.ofRows
private theorem box12112_18_gram801_right_eq : splitChild? row12112Orientation.signs box12112_18_gram801_run0 0 0 2 3 (55705598872568) true = box12112_18_gram801_right := by decide +kernel

private def box12112_18_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram801_left.bind (run row12112Orientation.signs 9 0x8062865265328032603232b6b283b873b362))).map Grid.toRows)
private def box12112_18_gram802_run0 : Option (Grid 12) := box12112_18_gram802_run0Rows.map Grid.ofRows
private theorem box12112_18_gram802_run0_eq : (box12112_18_gram801_left.bind (run row12112Orientation.signs 9 0x8062865265328032603232b6b283b873b362)) = box12112_18_gram802_run0 := by decide +kernel

private theorem box12112_18_gram802_run : box12112_18_gram801_left.bind (run row12112Orientation.signs 9 0x8062865265328032603232b6b283b873b362) = box12112_18_gram802_run0 :=
  box12112_18_gram802_run0_eq

def box12112_18_gram802 : Tree 12 := .close 9 0x8062865265328032603232b6b283b873b362
private theorem box12112_18_gram802_checked : box12112_18_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram801_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram802_run (by decide +kernel)

private def box12112_18_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram801_right.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628130b173b2638062865381626532613260322130))).map Grid.toRows)
private def box12112_18_gram803_run0 : Option (Grid 12) := box12112_18_gram803_run0Rows.map Grid.ofRows
private theorem box12112_18_gram803_run0_eq : (box12112_18_gram801_right.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628130b173b2638062865381626532613260322130)) = box12112_18_gram803_run0 := by decide +kernel

private theorem box12112_18_gram803_run : box12112_18_gram801_right.bind (run row12112Orientation.signs 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628130b173b2638062865381626532613260322130) = box12112_18_gram803_run0 :=
  box12112_18_gram803_run0_eq

private def box12112_18_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram803_run0 0 0 3 6 (135844372421546) false).map Grid.toRows)
private def box12112_18_gram803_left : Option (Grid 12) := box12112_18_gram803_leftRows.map Grid.ofRows
private theorem box12112_18_gram803_left_eq : splitChild? row12112Orientation.signs box12112_18_gram803_run0 0 0 3 6 (135844372421546) false = box12112_18_gram803_left := by decide +kernel

private def box12112_18_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram803_run0 0 0 3 6 (135844372421546) true).map Grid.toRows)
private def box12112_18_gram803_right : Option (Grid 12) := box12112_18_gram803_rightRows.map Grid.ofRows
private theorem box12112_18_gram803_right_eq : splitChild? row12112Orientation.signs box12112_18_gram803_run0 0 0 3 6 (135844372421546) true = box12112_18_gram803_right := by decide +kernel

private def box12112_18_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram803_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b8737563b2637263b362513251867683b26386535162653261326032))).map Grid.toRows)
private def box12112_18_gram804_run0 : Option (Grid 12) := box12112_18_gram804_run0Rows.map Grid.ofRows
private theorem box12112_18_gram804_run0_eq : (box12112_18_gram803_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b8737563b2637263b362513251867683b26386535162653261326032)) = box12112_18_gram804_run0 := by decide +kernel

private theorem box12112_18_gram804_run : box12112_18_gram803_left.bind (run row12112Orientation.signs 29 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b8737563b2637263b362513251867683b26386535162653261326032) = box12112_18_gram804_run0 :=
  box12112_18_gram804_run0_eq

private def box12112_18_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram804_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram804_left : Option (Grid 12) := box12112_18_gram804_leftRows.map Grid.ofRows
private theorem box12112_18_gram804_left_eq : splitChild? row12112Orientation.signs box12112_18_gram804_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram804_left := by decide +kernel

private def box12112_18_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram804_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram804_right : Option (Grid 12) := box12112_18_gram804_rightRows.map Grid.ofRows
private theorem box12112_18_gram804_right_eq : splitChild? row12112Orientation.signs box12112_18_gram804_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram804_right := by decide +kernel

private def box12112_18_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram804_left.bind (run row12112Orientation.signs 32 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b3628062653260324391213093b632b672b3b873b263b3729172b362b980213032b6728572b3b873b263b063b372b3627521728572b3b263b372b3629062927175217285b26351826082b362))).map Grid.toRows)
private def box12112_18_gram805_run0 : Option (Grid 12) := box12112_18_gram805_run0Rows.map Grid.ofRows
private theorem box12112_18_gram805_run0_eq : (box12112_18_gram804_left.bind (run row12112Orientation.signs 32 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b3628062653260324391213093b632b672b3b873b263b3729172b362b980213032b6728572b3b873b263b063b372b3627521728572b3b263b372b3629062927175217285b26351826082b362)) = box12112_18_gram805_run0 := by decide +kernel

private def box12112_18_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram805_run0.bind (run row12112Orientation.signs 32 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b36280626532603243912130))).map Grid.toRows)
private def box12112_18_gram805_run32 : Option (Grid 12) := box12112_18_gram805_run32Rows.map Grid.ofRows
private theorem box12112_18_gram805_run32_eq : (box12112_18_gram805_run0.bind (run row12112Orientation.signs 32 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b36280626532603243912130)) = box12112_18_gram805_run32 := by decide +kernel

private def box12112_18_gram805_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram805_run32.bind (run row12112Orientation.signs 26 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8))).map Grid.toRows)
private def box12112_18_gram805_run64 : Option (Grid 12) := box12112_18_gram805_run64Rows.map Grid.ofRows
private theorem box12112_18_gram805_run64_eq : (box12112_18_gram805_run32.bind (run row12112Orientation.signs 26 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8)) = box12112_18_gram805_run64 := by decide +kernel

private theorem box12112_18_gram805_run : box12112_18_gram804_left.bind (run row12112Orientation.signs 90 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b3628062653260324391213093b632b672b3b873b263b3729172b362b980213032b6728572b3b873b263b063b372b3627521728572b3b263b372b3629062927175217285b26351826082b362) = box12112_18_gram805_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b3628062653260324391213093b632b672b3b873b263b3729172b362b980213032b6728572b3b873b263b063b372b3627521728572b3b263b372b3629062927175217285b26351826082b362 box12112_18_gram805_run0_eq (run_from_eq row12112Orientation.signs 32 26 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b36280626532603243912130 box12112_18_gram805_run32_eq (box12112_18_gram805_run64_eq))

def box12112_18_gram805 : Tree 12 := .close 90 0x54b1b571b451b541b5217521b421213054ba51ba32b6b1a4a19472b3b372b1729172b362a152b532b432513243212130421053b8a2b832b6a8b542a572b3b5837183b873b2635182b372b362b5324391403181302130a2b832b6a8b5b873b563b263b582b3729172b3628062653260324391213093b632b672b3b873b263b3729172b362b980213032b6728572b3b873b263b063b372b3627521728572b3b263b372b3629062927175217285b26351826082b362
private theorem box12112_18_gram805_checked : box12112_18_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram805_run (by decide +kernel)

private def box12112_18_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram804_right.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_18_gram806_run0 : Option (Grid 12) := box12112_18_gram806_run0Rows.map Grid.ofRows
private theorem box12112_18_gram806_run0_eq : (box12112_18_gram804_right.bind (run row12112Orientation.signs 1 0xb832)) = box12112_18_gram806_run0 := by decide +kernel

private theorem box12112_18_gram806_run : box12112_18_gram804_right.bind (run row12112Orientation.signs 1 0xb832) = box12112_18_gram806_run0 :=
  box12112_18_gram806_run0_eq

def box12112_18_gram806 : Tree 12 := .close 1 0xb832
private theorem box12112_18_gram806_checked : box12112_18_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram804_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram806_run (by decide +kernel)

def box12112_18_gram804 : Tree 12 := .split 29 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b8737563b2637263b362513251867683b26386535162653261326032 2 8 (-92309950884087) box12112_18_gram805 box12112_18_gram806
private theorem box12112_18_gram804_checked : box12112_18_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram803_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram804_run box12112_18_gram804_left_eq box12112_18_gram804_right_eq box12112_18_gram805_checked box12112_18_gram806_checked

private def box12112_18_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram803_right.bind (run row12112Orientation.signs 30 0xb372b36232b6b2867285b8738673b3628231762175217280723081302130b38732b6b28651867083b87370638653b362816251628062653261326032))).map Grid.toRows)
private def box12112_18_gram807_run0 : Option (Grid 12) := box12112_18_gram807_run0Rows.map Grid.ofRows
private theorem box12112_18_gram807_run0_eq : (box12112_18_gram803_right.bind (run row12112Orientation.signs 30 0xb372b36232b6b2867285b8738673b3628231762175217280723081302130b38732b6b28651867083b87370638653b362816251628062653261326032)) = box12112_18_gram807_run0 := by decide +kernel

private theorem box12112_18_gram807_run : box12112_18_gram803_right.bind (run row12112Orientation.signs 30 0xb372b36232b6b2867285b8738673b3628231762175217280723081302130b38732b6b28651867083b87370638653b362816251628062653261326032) = box12112_18_gram807_run0 :=
  box12112_18_gram807_run0_eq

def box12112_18_gram807 : Tree 12 := .close 30 0xb372b36232b6b2867285b8738673b3628231762175217280723081302130b38732b6b28651867083b87370638653b362816251628062653261326032
private theorem box12112_18_gram807_checked : box12112_18_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram803_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram807_run (by decide +kernel)

def box12112_18_gram803 : Tree 12 := .split 28 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b3628130b173b2638062865381626532613260322130 3 6 (135844372421546) box12112_18_gram804 box12112_18_gram807
private theorem box12112_18_gram803_checked : box12112_18_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram801_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram803_run box12112_18_gram803_left_eq box12112_18_gram803_right_eq box12112_18_gram804_checked box12112_18_gram807_checked

def box12112_18_gram801 : Tree 12 := .split 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2636582 2 3 (55705598872568) box12112_18_gram802 box12112_18_gram803
private theorem box12112_18_gram801_checked : box12112_18_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram801_run box12112_18_gram801_left_eq box12112_18_gram801_right_eq box12112_18_gram802_checked box12112_18_gram803_checked

private def box12112_18_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram800_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_18_gram808_run0 : Option (Grid 12) := box12112_18_gram808_run0Rows.map Grid.ofRows
private theorem box12112_18_gram808_run0_eq : (box12112_18_gram800_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_18_gram808_run0 := by decide +kernel

private theorem box12112_18_gram808_run : box12112_18_gram800_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_18_gram808_run0 :=
  box12112_18_gram808_run0_eq

def box12112_18_gram808 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_18_gram808_checked : box12112_18_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram800_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram808_run (by decide +kernel)

def box12112_18_gram800 : Tree 12 := .split 12 0xb387b873b362b387b873b263b362b3878673b863b2636130 2 8 (-69312436210029) box12112_18_gram801 box12112_18_gram808
private theorem box12112_18_gram800_checked : box12112_18_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram799_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram800_run box12112_18_gram800_left_eq box12112_18_gram800_right_eq box12112_18_gram801_checked box12112_18_gram808_checked

private def box12112_18_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram799_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_18_gram809_run0 : Option (Grid 12) := box12112_18_gram809_run0Rows.map Grid.ofRows
private theorem box12112_18_gram809_run0_eq : (box12112_18_gram799_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_18_gram809_run0 := by decide +kernel

private theorem box12112_18_gram809_run : box12112_18_gram799_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_18_gram809_run0 :=
  box12112_18_gram809_run0_eq

def box12112_18_gram809 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_18_gram809_checked : box12112_18_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram809_run (by decide +kernel)

def box12112_18_gram799 : Tree 12 := .split 1 0x6032 3 6 (159662089699155) box12112_18_gram800 box12112_18_gram809
private theorem box12112_18_gram799_checked : box12112_18_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram798_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram799_run box12112_18_gram799_left_eq box12112_18_gram799_right_eq box12112_18_gram800_checked box12112_18_gram809_checked

private def box12112_18_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram798_right.bind (run row12112Orientation.signs 32 0x86738162823176217283867381628231762121303210728386738162613282317621213032107283816282312130321081622130321021303210867376326132213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_18_gram810_run0 : Option (Grid 12) := box12112_18_gram810_run0Rows.map Grid.ofRows
private theorem box12112_18_gram810_run0_eq : (box12112_18_gram798_right.bind (run row12112Orientation.signs 32 0x86738162823176217283867381628231762121303210728386738162613282317621213032107283816282312130321081622130321021303210867376326132213061203210728321303210425372302130)) = box12112_18_gram810_run0 := by decide +kernel

private def box12112_18_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram810_run0.bind (run row12112Orientation.signs 9 0x867381628231762172838673816282317621))).map Grid.toRows)
private def box12112_18_gram810_run32 : Option (Grid 12) := box12112_18_gram810_run32Rows.map Grid.ofRows
private theorem box12112_18_gram810_run32_eq : (box12112_18_gram810_run0.bind (run row12112Orientation.signs 9 0x867381628231762172838673816282317621)) = box12112_18_gram810_run32 := by decide +kernel

private theorem box12112_18_gram810_run : box12112_18_gram798_right.bind (run row12112Orientation.signs 41 0x86738162823176217283867381628231762121303210728386738162613282317621213032107283816282312130321081622130321021303210867376326132213061203210728321303210425372302130) = box12112_18_gram810_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x86738162823176217283867381628231762121303210728386738162613282317621213032107283816282312130321081622130321021303210867376326132213061203210728321303210425372302130 box12112_18_gram810_run0_eq (box12112_18_gram810_run32_eq)

private def box12112_18_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram810_run32 0 0 3 6 (159662089699155) false).map Grid.toRows)
private def box12112_18_gram810_left : Option (Grid 12) := box12112_18_gram810_leftRows.map Grid.ofRows
private theorem box12112_18_gram810_left_eq : splitChild? row12112Orientation.signs box12112_18_gram810_run32 0 0 3 6 (159662089699155) false = box12112_18_gram810_left := by decide +kernel

private def box12112_18_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram810_run32 0 0 3 6 (159662089699155) true).map Grid.toRows)
private def box12112_18_gram810_right : Option (Grid 12) := box12112_18_gram810_rightRows.map Grid.ofRows
private theorem box12112_18_gram810_right_eq : splitChild? row12112Orientation.signs box12112_18_gram810_run32 0 0 3 6 (159662089699155) true = box12112_18_gram810_right := by decide +kernel

private def box12112_18_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram810_left.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b26340317621432142106182608243918231723170314031b120b387a1947183b873b06370636082b36293629162816243919271823186217683b263726361829362916281626132603292718231))).map Grid.toRows)
private def box12112_18_gram811_run0 : Option (Grid 12) := box12112_18_gram811_run0Rows.map Grid.ofRows
private theorem box12112_18_gram811_run0_eq : (box12112_18_gram810_left.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b26340317621432142106182608243918231723170314031b120b387a1947183b873b06370636082b36293629162816243919271823186217683b263726361829362916281626132603292718231)) = box12112_18_gram811_run0 := by decide +kernel

private def box12112_18_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram811_run0.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b263403176214321421061826082))).map Grid.toRows)
private def box12112_18_gram811_run32 : Option (Grid 12) := box12112_18_gram811_run32Rows.map Grid.ofRows
private theorem box12112_18_gram811_run32_eq : (box12112_18_gram811_run0.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b263403176214321421061826082)) = box12112_18_gram811_run32 := by decide +kernel

private def box12112_18_gram811_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram811_run32.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b2614031))).map Grid.toRows)
private def box12112_18_gram811_run64 : Option (Grid 12) := box12112_18_gram811_run64Rows.map Grid.ofRows
private theorem box12112_18_gram811_run64_eq : (box12112_18_gram811_run32.bind (run row12112Orientation.signs 32 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b2614031)) = box12112_18_gram811_run64 := by decide +kernel

private def box12112_18_gram811_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram811_run64.bind (run row12112Orientation.signs 29 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873))).map Grid.toRows)
private def box12112_18_gram811_run96 : Option (Grid 12) := box12112_18_gram811_run96Rows.map Grid.ofRows
private theorem box12112_18_gram811_run96_eq : (box12112_18_gram811_run64.bind (run row12112Orientation.signs 29 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873)) = box12112_18_gram811_run96 := by decide +kernel

private theorem box12112_18_gram811_run : box12112_18_gram810_left.bind (run row12112Orientation.signs 125 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b26340317621432142106182608243918231723170314031b120b387a1947183b873b06370636082b36293629162816243919271823186217683b263726361829362916281626132603292718231) = box12112_18_gram811_run96 :=
  run_from_eq row12112Orientation.signs 32 93 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b26340317621432142106182608243918231723170314031b120b387a1947183b873b06370636082b36293629162816243919271823186217683b263726361829362916281626132603292718231 box12112_18_gram811_run0_eq (run_from_eq row12112Orientation.signs 32 61 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b263403176214321421061826082 box12112_18_gram811_run32_eq (run_from_eq row12112Orientation.signs 32 29 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b2614031 box12112_18_gram811_run64_eq (box12112_18_gram811_run96_eq)))

private def box12112_18_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram811_run96 0 0 2 8 (-88560970564222) false).map Grid.toRows)
private def box12112_18_gram811_left : Option (Grid 12) := box12112_18_gram811_leftRows.map Grid.ofRows
private theorem box12112_18_gram811_left_eq : splitChild? row12112Orientation.signs box12112_18_gram811_run96 0 0 2 8 (-88560970564222) false = box12112_18_gram811_left := by decide +kernel

private def box12112_18_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram811_run96 0 0 2 8 (-88560970564222) true).map Grid.toRows)
private def box12112_18_gram811_right : Option (Grid 12) := box12112_18_gram811_rightRows.map Grid.ofRows
private theorem box12112_18_gram811_right_eq : splitChild? row12112Orientation.signs box12112_18_gram811_run96 0 0 2 8 (-88560970564222) true = box12112_18_gram811_right := by decide +kernel

private def box12112_18_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram811_left.bind (run row12112Orientation.signs 6 0xb062b032b271b2417231b321))).map Grid.toRows)
private def box12112_18_gram812_run0 : Option (Grid 12) := box12112_18_gram812_run0Rows.map Grid.ofRows
private theorem box12112_18_gram812_run0_eq : (box12112_18_gram811_left.bind (run row12112Orientation.signs 6 0xb062b032b271b2417231b321)) = box12112_18_gram812_run0 := by decide +kernel

private theorem box12112_18_gram812_run : box12112_18_gram811_left.bind (run row12112Orientation.signs 6 0xb062b032b271b2417231b321) = box12112_18_gram812_run0 :=
  box12112_18_gram812_run0_eq

def box12112_18_gram812 : Tree 12 := .close 6 0xb062b032b271b2417231b321
private theorem box12112_18_gram812_checked : box12112_18_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram812_run (by decide +kernel)

private def box12112_18_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram811_right.bind (run row12112Orientation.signs 3 0xb271b2617280))).map Grid.toRows)
private def box12112_18_gram813_run0 : Option (Grid 12) := box12112_18_gram813_run0Rows.map Grid.ofRows
private theorem box12112_18_gram813_run0_eq : (box12112_18_gram811_right.bind (run row12112Orientation.signs 3 0xb271b2617280)) = box12112_18_gram813_run0 := by decide +kernel

private theorem box12112_18_gram813_run : box12112_18_gram811_right.bind (run row12112Orientation.signs 3 0xb271b2617280) = box12112_18_gram813_run0 :=
  box12112_18_gram813_run0_eq

def box12112_18_gram813 : Tree 12 := .close 3 0xb271b2617280
private theorem box12112_18_gram813_checked : box12112_18_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram813_run (by decide +kernel)

def box12112_18_gram811 : Tree 12 := .split 125 0xb3874296b87371b2b172b342b142b261b421642143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172b362a1426432b2614031b42143214230b3874296b1a4b873b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b8738453b362a142b4324031432164804230b387b8738453b1324031432142304031432142308673b26340317621432142106182608243918231723170314031b120b387a1947183b873b06370636082b36293629162816243919271823186217683b263726361829362916281626132603292718231 2 8 (-88560970564222) box12112_18_gram812 box12112_18_gram813
private theorem box12112_18_gram811_checked : box12112_18_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram811_run box12112_18_gram811_left_eq box12112_18_gram811_right_eq box12112_18_gram812_checked box12112_18_gram813_checked

private def box12112_18_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram810_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_18_gram814_run0 : Option (Grid 12) := box12112_18_gram814_run0Rows.map Grid.ofRows
private theorem box12112_18_gram814_run0_eq : (box12112_18_gram810_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_18_gram814_run0 := by decide +kernel

private theorem box12112_18_gram814_run : box12112_18_gram810_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_18_gram814_run0 :=
  box12112_18_gram814_run0_eq

def box12112_18_gram814 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_18_gram814_checked : box12112_18_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram814_run (by decide +kernel)

def box12112_18_gram810 : Tree 12 := .split 41 0x86738162823176217283867381628231762121303210728386738162613282317621213032107283816282312130321081622130321021303210867376326132213061203210728321303210425372302130 3 6 (159662089699155) box12112_18_gram811 box12112_18_gram814
private theorem box12112_18_gram810_checked : box12112_18_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram798_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram810_run box12112_18_gram810_left_eq box12112_18_gram810_right_eq box12112_18_gram811_checked box12112_18_gram814_checked

def box12112_18_gram798 : Tree 12 := .split 0 0x0 2 3 (88093790883222) box12112_18_gram799 box12112_18_gram810
theorem box12112_18_gram798_checked : box12112_18_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram798_run box12112_18_gram798_left_eq box12112_18_gram798_right_eq box12112_18_gram799_checked box12112_18_gram810_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
