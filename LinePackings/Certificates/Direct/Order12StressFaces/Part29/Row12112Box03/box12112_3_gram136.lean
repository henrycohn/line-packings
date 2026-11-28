module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram135_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_3_gram136_run0 : Option (Grid 12) := box12112_3_gram136_run0Rows.map Grid.ofRows
private theorem box12112_3_gram136_run0_eq : (box12112_3_gram135_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_3_gram136_run0 := by decide +kernel

private theorem box12112_3_gram136_run : box12112_3_gram135_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_3_gram136_run0 :=
  box12112_3_gram136_run0_eq

private def box12112_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram136_run0 0 0 3 6 (-13577571635840) false).map Grid.toRows)
private def box12112_3_gram136_left : Option (Grid 12) := box12112_3_gram136_leftRows.map Grid.ofRows
private theorem box12112_3_gram136_left_eq : splitChild? row12112Orientation.signs box12112_3_gram136_run0 0 0 3 6 (-13577571635840) false = box12112_3_gram136_left := by decide +kernel

private def box12112_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram136_run0 0 0 3 6 (-13577571635840) true).map Grid.toRows)
private def box12112_3_gram136_right : Option (Grid 12) := box12112_3_gram136_rightRows.map Grid.ofRows
private theorem box12112_3_gram136_right_eq : splitChild? row12112Orientation.signs box12112_3_gram136_run0 0 0 3 6 (-13577571635840) true = box12112_3_gram136_right := by decide +kernel

private def box12112_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram136_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_3_gram137_run0 : Option (Grid 12) := box12112_3_gram137_run0Rows.map Grid.ofRows
private theorem box12112_3_gram137_run0_eq : (box12112_3_gram136_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_3_gram137_run0 := by decide +kernel

private theorem box12112_3_gram137_run : box12112_3_gram136_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_3_gram137_run0 :=
  box12112_3_gram137_run0_eq

private def box12112_3_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram137_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram137_left : Option (Grid 12) := box12112_3_gram137_leftRows.map Grid.ofRows
private theorem box12112_3_gram137_left_eq : splitChild? row12112Orientation.signs box12112_3_gram137_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram137_left := by decide +kernel

private def box12112_3_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram137_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram137_right : Option (Grid 12) := box12112_3_gram137_rightRows.map Grid.ofRows
private theorem box12112_3_gram137_right_eq : splitChild? row12112Orientation.signs box12112_3_gram137_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram137_right := by decide +kernel

private def box12112_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram137_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_3_gram138_run0 : Option (Grid 12) := box12112_3_gram138_run0Rows.map Grid.ofRows
private theorem box12112_3_gram138_run0_eq : (box12112_3_gram137_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_3_gram138_run0 := by decide +kernel

private theorem box12112_3_gram138_run : box12112_3_gram137_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_3_gram138_run0 :=
  box12112_3_gram138_run0_eq

private def box12112_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram138_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram138_left : Option (Grid 12) := box12112_3_gram138_leftRows.map Grid.ofRows
private theorem box12112_3_gram138_left_eq : splitChild? row12112Orientation.signs box12112_3_gram138_run0 0 0 2 3 (30756420814440) false = box12112_3_gram138_left := by decide +kernel

private def box12112_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram138_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram138_right : Option (Grid 12) := box12112_3_gram138_rightRows.map Grid.ofRows
private theorem box12112_3_gram138_right_eq : splitChild? row12112Orientation.signs box12112_3_gram138_run0 0 0 2 3 (30756420814440) true = box12112_3_gram138_right := by decide +kernel

private def box12112_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram138_left.bind (run row12112Orientation.signs 32 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532b432425154baa7b8a2b8a8b5b873b263b372b832b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130))).map Grid.toRows)
private def box12112_3_gram139_run0 : Option (Grid 12) := box12112_3_gram139_run0Rows.map Grid.ofRows
private theorem box12112_3_gram139_run0_eq : (box12112_3_gram138_left.bind (run row12112Orientation.signs 32 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532b432425154baa7b8a2b8a8b5b873b263b372b832b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130)) = box12112_3_gram139_run0 := by decide +kernel

private def box12112_3_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram139_run0.bind (run row12112Orientation.signs 24 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532))).map Grid.toRows)
private def box12112_3_gram139_run32 : Option (Grid 12) := box12112_3_gram139_run32Rows.map Grid.ofRows
private theorem box12112_3_gram139_run32_eq : (box12112_3_gram139_run0.bind (run row12112Orientation.signs 24 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532)) = box12112_3_gram139_run32 := by decide +kernel

private theorem box12112_3_gram139_run : box12112_3_gram138_left.bind (run row12112Orientation.signs 56 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532b432425154baa7b8a2b8a8b5b873b263b372b832b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130) = box12112_3_gram139_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532b432425154baa7b8a2b8a8b5b873b263b372b832b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130 box12112_3_gram139_run0_eq (box12112_3_gram139_run32_eq)

def box12112_3_gram139 : Tree 12 := .close 56 0x51bab1a4b45343b2b432b132a1324251a34154baa3b542a543b2b432425154baa2b8a3b7a8b542a5b372a152b832b532b432425154baa7b8a2b8a8b5b873b263b372b832b532b263b372b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130
private theorem box12112_3_gram139_checked : box12112_3_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram139_run (by decide +kernel)

private def box12112_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram138_right.bind (run row12112Orientation.signs 17 0x72857532728575327285752151325032728372635063516286526532813260322130))).map Grid.toRows)
private def box12112_3_gram140_run0 : Option (Grid 12) := box12112_3_gram140_run0Rows.map Grid.ofRows
private theorem box12112_3_gram140_run0_eq : (box12112_3_gram138_right.bind (run row12112Orientation.signs 17 0x72857532728575327285752151325032728372635063516286526532813260322130)) = box12112_3_gram140_run0 := by decide +kernel

private theorem box12112_3_gram140_run : box12112_3_gram138_right.bind (run row12112Orientation.signs 17 0x72857532728575327285752151325032728372635063516286526532813260322130) = box12112_3_gram140_run0 :=
  box12112_3_gram140_run0_eq

private def box12112_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram140_run0 0 0 3 6 (-25694478668519) false).map Grid.toRows)
private def box12112_3_gram140_left : Option (Grid 12) := box12112_3_gram140_leftRows.map Grid.ofRows
private theorem box12112_3_gram140_left_eq : splitChild? row12112Orientation.signs box12112_3_gram140_run0 0 0 3 6 (-25694478668519) false = box12112_3_gram140_left := by decide +kernel

private def box12112_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram140_run0 0 0 3 6 (-25694478668519) true).map Grid.toRows)
private def box12112_3_gram140_right : Option (Grid 12) := box12112_3_gram140_rightRows.map Grid.ofRows
private theorem box12112_3_gram140_right_eq : splitChild? row12112Orientation.signs box12112_3_gram140_run0 0 0 3 6 (-25694478668519) true = box12112_3_gram140_right := by decide +kernel

private def box12112_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram140_left.bind (run row12112Orientation.signs 11 0x9071b165918392639362906265327132703260329271))).map Grid.toRows)
private def box12112_3_gram141_run0 : Option (Grid 12) := box12112_3_gram141_run0Rows.map Grid.ofRows
private theorem box12112_3_gram141_run0_eq : (box12112_3_gram140_left.bind (run row12112Orientation.signs 11 0x9071b165918392639362906265327132703260329271)) = box12112_3_gram141_run0 := by decide +kernel

private theorem box12112_3_gram141_run : box12112_3_gram140_left.bind (run row12112Orientation.signs 11 0x9071b165918392639362906265327132703260329271) = box12112_3_gram141_run0 :=
  box12112_3_gram141_run0_eq

private def box12112_3_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram141_run0 0 0 2 8 (-145367422040527) false).map Grid.toRows)
private def box12112_3_gram141_left : Option (Grid 12) := box12112_3_gram141_leftRows.map Grid.ofRows
private theorem box12112_3_gram141_left_eq : splitChild? row12112Orientation.signs box12112_3_gram141_run0 0 0 2 8 (-145367422040527) false = box12112_3_gram141_left := by decide +kernel

private def box12112_3_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram141_run0 0 0 2 8 (-145367422040527) true).map Grid.toRows)
private def box12112_3_gram141_right : Option (Grid 12) := box12112_3_gram141_rightRows.map Grid.ofRows
private theorem box12112_3_gram141_right_eq : splitChild? row12112Orientation.signs box12112_3_gram141_run0 0 0 2 8 (-145367422040527) true = box12112_3_gram141_right := by decide +kernel

private def box12112_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram141_left.bind (run row12112Orientation.signs 23 0x92869285956386926582956293629271869082967296928690867285753286909065768372839582508280528632))).map Grid.toRows)
private def box12112_3_gram142_run0 : Option (Grid 12) := box12112_3_gram142_run0Rows.map Grid.ofRows
private theorem box12112_3_gram142_run0_eq : (box12112_3_gram141_left.bind (run row12112Orientation.signs 23 0x92869285956386926582956293629271869082967296928690867285753286909065768372839582508280528632)) = box12112_3_gram142_run0 := by decide +kernel

private theorem box12112_3_gram142_run : box12112_3_gram141_left.bind (run row12112Orientation.signs 23 0x92869285956386926582956293629271869082967296928690867285753286909065768372839582508280528632) = box12112_3_gram142_run0 :=
  box12112_3_gram142_run0_eq

def box12112_3_gram142 : Tree 12 := .close 23 0x92869285956386926582956293629271869082967296928690867285753286909065768372839582508280528632
private theorem box12112_3_gram142_checked : box12112_3_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram142_run (by decide +kernel)

private def box12112_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram141_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b372917271329286b276768372838632))).map Grid.toRows)
private def box12112_3_gram143_run0 : Option (Grid 12) := box12112_3_gram143_run0Rows.map Grid.ofRows
private theorem box12112_3_gram143_run0_eq : (box12112_3_gram141_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b372917271329286b276768372838632)) = box12112_3_gram143_run0 := by decide +kernel

private theorem box12112_3_gram143_run : box12112_3_gram141_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194b563b263b372917271329286b276768372838632) = box12112_3_gram143_run0 :=
  box12112_3_gram143_run0_eq

def box12112_3_gram143 : Tree 12 := .close 13 0x21b7b1a5a194b563b263b372917271329286b276768372838632
private theorem box12112_3_gram143_checked : box12112_3_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram143_run (by decide +kernel)

def box12112_3_gram141 : Tree 12 := .split 11 0x9071b165918392639362906265327132703260329271 2 8 (-145367422040527) box12112_3_gram142 box12112_3_gram143
private theorem box12112_3_gram141_checked : box12112_3_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram141_run box12112_3_gram141_left_eq box12112_3_gram141_right_eq box12112_3_gram142_checked box12112_3_gram143_checked

private def box12112_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram140_right.bind (run row12112Orientation.signs 11 0xb1659362906286527532653271326132703260329271))).map Grid.toRows)
private def box12112_3_gram144_run0 : Option (Grid 12) := box12112_3_gram144_run0Rows.map Grid.ofRows
private theorem box12112_3_gram144_run0_eq : (box12112_3_gram140_right.bind (run row12112Orientation.signs 11 0xb1659362906286527532653271326132703260329271)) = box12112_3_gram144_run0 := by decide +kernel

private theorem box12112_3_gram144_run : box12112_3_gram140_right.bind (run row12112Orientation.signs 11 0xb1659362906286527532653271326132703260329271) = box12112_3_gram144_run0 :=
  box12112_3_gram144_run0_eq

private def box12112_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram144_run0 0 0 2 8 (-145367422040527) false).map Grid.toRows)
private def box12112_3_gram144_left : Option (Grid 12) := box12112_3_gram144_leftRows.map Grid.ofRows
private theorem box12112_3_gram144_left_eq : splitChild? row12112Orientation.signs box12112_3_gram144_run0 0 0 2 8 (-145367422040527) false = box12112_3_gram144_left := by decide +kernel

private def box12112_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram144_run0 0 0 2 8 (-145367422040527) true).map Grid.toRows)
private def box12112_3_gram144_right : Option (Grid 12) := box12112_3_gram144_rightRows.map Grid.ofRows
private theorem box12112_3_gram144_right_eq : splitChild? row12112Orientation.signs box12112_3_gram144_run0 0 0 2 8 (-145367422040527) true = box12112_3_gram144_right := by decide +kernel

private def box12112_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram144_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b5636582b372b132713272818690619881969086b376b27676839183816393629071869092869065958271327032927190718690728590659582753271327032927190717285a194728391835082805286328132))).map Grid.toRows)
private def box12112_3_gram145_run0 : Option (Grid 12) := box12112_3_gram145_run0Rows.map Grid.ofRows
private theorem box12112_3_gram145_run0_eq : (box12112_3_gram144_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b5636582b372b132713272818690619881969086b376b27676839183816393629071869092869065958271327032927190718690728590659582753271327032927190717285a194728391835082805286328132)) = box12112_3_gram145_run0 := by decide +kernel

private def box12112_3_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram145_run0.bind (run row12112Orientation.signs 14 0x61b7b176b1a57683b5636582b372b132713272818690619881969086))).map Grid.toRows)
private def box12112_3_gram145_run32 : Option (Grid 12) := box12112_3_gram145_run32Rows.map Grid.ofRows
private theorem box12112_3_gram145_run32_eq : (box12112_3_gram145_run0.bind (run row12112Orientation.signs 14 0x61b7b176b1a57683b5636582b372b132713272818690619881969086)) = box12112_3_gram145_run32 := by decide +kernel

private theorem box12112_3_gram145_run : box12112_3_gram144_left.bind (run row12112Orientation.signs 46 0x61b7b176b1a57683b5636582b372b132713272818690619881969086b376b27676839183816393629071869092869065958271327032927190718690728590659582753271327032927190717285a194728391835082805286328132) = box12112_3_gram145_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x61b7b176b1a57683b5636582b372b132713272818690619881969086b376b27676839183816393629071869092869065958271327032927190718690728590659582753271327032927190717285a194728391835082805286328132 box12112_3_gram145_run0_eq (box12112_3_gram145_run32_eq)

def box12112_3_gram145 : Tree 12 := .close 46 0x61b7b176b1a57683b5636582b372b132713272818690619881969086b376b27676839183816393629071869092869065958271327032927190718690728590659582753271327032927190717285a194728391835082805286328132
private theorem box12112_3_gram145_checked : box12112_3_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram145_run (by decide +kernel)

private def box12112_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram144_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1949183b563b263b37293629286b2767683728386328132))).map Grid.toRows)
private def box12112_3_gram146_run0 : Option (Grid 12) := box12112_3_gram146_run0Rows.map Grid.ofRows
private theorem box12112_3_gram146_run0_eq : (box12112_3_gram144_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1949183b563b263b37293629286b2767683728386328132)) = box12112_3_gram146_run0 := by decide +kernel

private theorem box12112_3_gram146_run : box12112_3_gram144_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a1949183b563b263b37293629286b2767683728386328132) = box12112_3_gram146_run0 :=
  box12112_3_gram146_run0_eq

def box12112_3_gram146 : Tree 12 := .close 14 0x21b7b1a5a1949183b563b263b37293629286b2767683728386328132
private theorem box12112_3_gram146_checked : box12112_3_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram146_run (by decide +kernel)

def box12112_3_gram144 : Tree 12 := .split 11 0xb1659362906286527532653271326132703260329271 2 8 (-145367422040527) box12112_3_gram145 box12112_3_gram146
private theorem box12112_3_gram144_checked : box12112_3_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram144_run box12112_3_gram144_left_eq box12112_3_gram144_right_eq box12112_3_gram145_checked box12112_3_gram146_checked

def box12112_3_gram140 : Tree 12 := .split 17 0x72857532728575327285752151325032728372635063516286526532813260322130 3 6 (-25694478668519) box12112_3_gram141 box12112_3_gram144
private theorem box12112_3_gram140_checked : box12112_3_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram140_run box12112_3_gram140_left_eq box12112_3_gram140_right_eq box12112_3_gram141_checked box12112_3_gram144_checked

def box12112_3_gram138 : Tree 12 := .split 1 0xa285 2 3 (30756420814440) box12112_3_gram139 box12112_3_gram140
private theorem box12112_3_gram138_checked : box12112_3_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram137_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram138_run box12112_3_gram138_left_eq box12112_3_gram138_right_eq box12112_3_gram139_checked box12112_3_gram140_checked

private def box12112_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram137_right.bind (run row12112Orientation.signs 32 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b26381638153b8325132b387b873b2635163b3725162b8326532b3875386b873b863b263b37265325386b173b263b37265325386b276768372837263863276838652))).map Grid.toRows)
private def box12112_3_gram147_run0 : Option (Grid 12) := box12112_3_gram147_run0Rows.map Grid.ofRows
private theorem box12112_3_gram147_run0_eq : (box12112_3_gram137_right.bind (run row12112Orientation.signs 32 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b26381638153b8325132b387b873b2635163b3725162b8326532b3875386b873b863b263b37265325386b173b263b37265325386b276768372837263863276838652)) = box12112_3_gram147_run0 := by decide +kernel

private def box12112_3_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram147_run0.bind (run row12112Orientation.signs 32 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b263))).map Grid.toRows)
private def box12112_3_gram147_run32 : Option (Grid 12) := box12112_3_gram147_run32Rows.map Grid.ofRows
private theorem box12112_3_gram147_run32_eq : (box12112_3_gram147_run0.bind (run row12112Orientation.signs 32 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b263)) = box12112_3_gram147_run32 := by decide +kernel

private def box12112_3_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram147_run32.bind (run row12112Orientation.signs 1 0xa7b8))).map Grid.toRows)
private def box12112_3_gram147_run64 : Option (Grid 12) := box12112_3_gram147_run64Rows.map Grid.ofRows
private theorem box12112_3_gram147_run64_eq : (box12112_3_gram147_run32.bind (run row12112Orientation.signs 1 0xa7b8)) = box12112_3_gram147_run64 := by decide +kernel

private theorem box12112_3_gram147_run : box12112_3_gram137_right.bind (run row12112Orientation.signs 65 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b26381638153b8325132b387b873b2635163b3725162b8326532b3875386b873b863b263b37265325386b173b263b37265325386b276768372837263863276838652) = box12112_3_gram147_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b26381638153b8325132b387b873b2635163b3725162b8326532b3875386b873b863b263b37265325386b173b263b37265325386b276768372837263863276838652 box12112_3_gram147_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b263 box12112_3_gram147_run32_eq (box12112_3_gram147_run64_eq))

private def box12112_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram147_run64 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram147_left : Option (Grid 12) := box12112_3_gram147_leftRows.map Grid.ofRows
private theorem box12112_3_gram147_left_eq : splitChild? row12112Orientation.signs box12112_3_gram147_run64 0 0 2 3 (30756420814440) false = box12112_3_gram147_left := by decide +kernel

private def box12112_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram147_run64 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram147_right : Option (Grid 12) := box12112_3_gram147_rightRows.map Grid.ofRows
private theorem box12112_3_gram147_right_eq : splitChild? row12112Orientation.signs box12112_3_gram147_run64 0 0 2 3 (30756420814440) true = box12112_3_gram147_right := by decide +kernel

private def box12112_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram147_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5b873b563b832b5326532b132813251322130))).map Grid.toRows)
private def box12112_3_gram148_run0 : Option (Grid 12) := box12112_3_gram148_run0Rows.map Grid.ofRows
private theorem box12112_3_gram148_run0_eq : (box12112_3_gram147_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5b873b563b832b5326532b132813251322130)) = box12112_3_gram148_run0 := by decide +kernel

private theorem box12112_3_gram148_run : box12112_3_gram147_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5b873b563b832b5326532b132813251322130) = box12112_3_gram148_run0 :=
  box12112_3_gram148_run0_eq

def box12112_3_gram148 : Tree 12 := .close 13 0x51baa1b8a187a8b5b873b563b832b5326532b132813251322130
private theorem box12112_3_gram148_checked : box12112_3_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram148_run (by decide +kernel)

private def box12112_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram147_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_3_gram149_run0 : Option (Grid 12) := box12112_3_gram149_run0Rows.map Grid.ofRows
private theorem box12112_3_gram149_run0_eq : (box12112_3_gram147_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_3_gram149_run0 := by decide +kernel

private theorem box12112_3_gram149_run : box12112_3_gram147_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_3_gram149_run0 :=
  box12112_3_gram149_run0_eq

def box12112_3_gram149 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_3_gram149_checked : box12112_3_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram149_run (by decide +kernel)

def box12112_3_gram147 : Tree 12 := .split 65 0xa7b8a2b8b3875386a8b5b873b263b832b5326532b387b873b263b832b387538686b3b873b263b8326532b387b873b263b832b3875386b873b263b832b387b873b26381638153b8325132b387b873b2635163b3725162b8326532b3875386b873b863b263b37265325386b173b263b37265325386b276768372837263863276838652 2 3 (30756420814440) box12112_3_gram148 box12112_3_gram149
private theorem box12112_3_gram147_checked : box12112_3_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram137_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram147_run box12112_3_gram147_left_eq box12112_3_gram147_right_eq box12112_3_gram148_checked box12112_3_gram149_checked

def box12112_3_gram137 : Tree 12 := .split 2 0x65326132 2 8 (-133535555458156) box12112_3_gram138 box12112_3_gram147
private theorem box12112_3_gram137_checked : box12112_3_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram137_run box12112_3_gram137_left_eq box12112_3_gram137_right_eq box12112_3_gram138_checked box12112_3_gram147_checked

private def box12112_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram136_right.bind (run row12112Orientation.signs 5 0xb2635162653261326032))).map Grid.toRows)
private def box12112_3_gram150_run0 : Option (Grid 12) := box12112_3_gram150_run0Rows.map Grid.ofRows
private theorem box12112_3_gram150_run0_eq : (box12112_3_gram136_right.bind (run row12112Orientation.signs 5 0xb2635162653261326032)) = box12112_3_gram150_run0 := by decide +kernel

private theorem box12112_3_gram150_run : box12112_3_gram136_right.bind (run row12112Orientation.signs 5 0xb2635162653261326032) = box12112_3_gram150_run0 :=
  box12112_3_gram150_run0_eq

private def box12112_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram150_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram150_left : Option (Grid 12) := box12112_3_gram150_leftRows.map Grid.ofRows
private theorem box12112_3_gram150_left_eq : splitChild? row12112Orientation.signs box12112_3_gram150_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram150_left := by decide +kernel

private def box12112_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram150_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram150_right : Option (Grid 12) := box12112_3_gram150_rightRows.map Grid.ofRows
private theorem box12112_3_gram150_right_eq : splitChild? row12112Orientation.signs box12112_3_gram150_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram150_right := by decide +kernel

private theorem box12112_3_gram151_run : box12112_3_gram150_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram150_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram150_left

private def box12112_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram150_left 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram151_left : Option (Grid 12) := box12112_3_gram151_leftRows.map Grid.ofRows
private theorem box12112_3_gram151_left_eq : splitChild? row12112Orientation.signs box12112_3_gram150_left 0 0 2 3 (30756420814440) false = box12112_3_gram151_left := by decide +kernel

private def box12112_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram150_left 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram151_right : Option (Grid 12) := box12112_3_gram151_rightRows.map Grid.ofRows
private theorem box12112_3_gram151_right_eq : splitChild? row12112Orientation.signs box12112_3_gram150_left 0 0 2 3 (30756420814440) true = box12112_3_gram151_right := by decide +kernel

private def box12112_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram151_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132425154ba42a5b372a1525132a2b8a8b5b873b563b2635163b372b832b173b263b372728372637683b263865265322130))).map Grid.toRows)
private def box12112_3_gram152_run0 : Option (Grid 12) := box12112_3_gram152_run0Rows.map Grid.ofRows
private theorem box12112_3_gram152_run0_eq : (box12112_3_gram151_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132425154ba42a5b372a1525132a2b8a8b5b873b563b2635163b372b832b173b263b372728372637683b263865265322130)) = box12112_3_gram152_run0 := by decide +kernel

private theorem box12112_3_gram152_run : box12112_3_gram151_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132425154ba42a5b372a1525132a2b8a8b5b873b563b2635163b372b832b173b263b372728372637683b263865265322130) = box12112_3_gram152_run0 :=
  box12112_3_gram152_run0_eq

def box12112_3_gram152 : Tree 12 := .close 27 0xb1a4b432b132425154ba42a5b372a1525132a2b8a8b5b873b563b2635163b372b832b173b263b372728372637683b263865265322130
private theorem box12112_3_gram152_checked : box12112_3_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram152_run (by decide +kernel)

private def box12112_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram151_right.bind (run row12112Orientation.signs 32 0x7285b263b37275327285b263b372b263b3727532b263b372b263b372b263b372b263b37272857532728575327285753275217285752172837263b162813251322130))).map Grid.toRows)
private def box12112_3_gram153_run0 : Option (Grid 12) := box12112_3_gram153_run0Rows.map Grid.ofRows
private theorem box12112_3_gram153_run0_eq : (box12112_3_gram151_right.bind (run row12112Orientation.signs 32 0x7285b263b37275327285b263b372b263b3727532b263b372b263b372b263b372b263b37272857532728575327285753275217285752172837263b162813251322130)) = box12112_3_gram153_run0 := by decide +kernel

private def box12112_3_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram153_run0.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_3_gram153_run32 : Option (Grid 12) := box12112_3_gram153_run32Rows.map Grid.ofRows
private theorem box12112_3_gram153_run32_eq : (box12112_3_gram153_run0.bind (run row12112Orientation.signs 1 0x7285)) = box12112_3_gram153_run32 := by decide +kernel

private theorem box12112_3_gram153_run : box12112_3_gram151_right.bind (run row12112Orientation.signs 33 0x7285b263b37275327285b263b372b263b3727532b263b372b263b372b263b372b263b37272857532728575327285753275217285752172837263b162813251322130) = box12112_3_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x7285b263b37275327285b263b372b263b3727532b263b372b263b372b263b372b263b37272857532728575327285753275217285752172837263b162813251322130 box12112_3_gram153_run0_eq (box12112_3_gram153_run32_eq)

private def box12112_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram153_run32 0 0 3 6 (-1460664603161) false).map Grid.toRows)
private def box12112_3_gram153_left : Option (Grid 12) := box12112_3_gram153_leftRows.map Grid.ofRows
private theorem box12112_3_gram153_left_eq : splitChild? row12112Orientation.signs box12112_3_gram153_run32 0 0 3 6 (-1460664603161) false = box12112_3_gram153_left := by decide +kernel

private def box12112_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram153_run32 0 0 3 6 (-1460664603161) true).map Grid.toRows)
private def box12112_3_gram153_right : Option (Grid 12) := box12112_3_gram153_rightRows.map Grid.ofRows
private theorem box12112_3_gram153_right_eq : splitChild? row12112Orientation.signs box12112_3_gram153_run32 0 0 3 6 (-1460664603161) true = box12112_3_gram153_right := by decide +kernel

private def box12112_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram153_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_3_gram154_run0 : Option (Grid 12) := box12112_3_gram154_run0Rows.map Grid.ofRows
private theorem box12112_3_gram154_run0_eq : (box12112_3_gram153_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271)) = box12112_3_gram154_run0 := by decide +kernel

private theorem box12112_3_gram154_run : box12112_3_gram153_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271) = box12112_3_gram154_run0 :=
  box12112_3_gram154_run0_eq

def box12112_3_gram154 : Tree 12 := .close 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_3_gram154_checked : box12112_3_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram154_run (by decide +kernel)

private def box12112_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram153_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b26393626532b1329271))).map Grid.toRows)
private def box12112_3_gram155_run0 : Option (Grid 12) := box12112_3_gram155_run0Rows.map Grid.ofRows
private theorem box12112_3_gram155_run0_eq : (box12112_3_gram153_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b26393626532b1329271)) = box12112_3_gram155_run0 := by decide +kernel

private theorem box12112_3_gram155_run : box12112_3_gram153_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b26393626532b1329271) = box12112_3_gram155_run0 :=
  box12112_3_gram155_run0_eq

def box12112_3_gram155 : Tree 12 := .close 16 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b26393626532b1329271
private theorem box12112_3_gram155_checked : box12112_3_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram155_run (by decide +kernel)

def box12112_3_gram153 : Tree 12 := .split 33 0x7285b263b37275327285b263b372b263b3727532b263b372b263b372b263b372b263b37272857532728575327285753275217285752172837263b162813251322130 3 6 (-1460664603161) box12112_3_gram154 box12112_3_gram155
private theorem box12112_3_gram153_checked : box12112_3_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram153_run box12112_3_gram153_left_eq box12112_3_gram153_right_eq box12112_3_gram154_checked box12112_3_gram155_checked

def box12112_3_gram151 : Tree 12 := .split 0 0x0 2 3 (30756420814440) box12112_3_gram152 box12112_3_gram153
private theorem box12112_3_gram151_checked : box12112_3_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram151_run box12112_3_gram151_left_eq box12112_3_gram151_right_eq box12112_3_gram152_checked box12112_3_gram153_checked

private def box12112_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram150_right.bind (run row12112Orientation.signs 32 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b8326532b032a2b8b387a385b873b263b832b3875386a8b5b873b863b563b2635082b387b873b8635063b372653281325386b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_3_gram156_run0 : Option (Grid 12) := box12112_3_gram156_run0Rows.map Grid.ofRows
private theorem box12112_3_gram156_run0_eq : (box12112_3_gram150_right.bind (run row12112Orientation.signs 32 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b8326532b032a2b8b387a385b873b263b832b3875386a8b5b873b863b563b2635082b387b873b8635063b372653281325386b2767683728372638163863276838652)) = box12112_3_gram156_run0 := by decide +kernel

private def box12112_3_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram156_run0.bind (run row12112Orientation.signs 32 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b832))).map Grid.toRows)
private def box12112_3_gram156_run32 : Option (Grid 12) := box12112_3_gram156_run32Rows.map Grid.ofRows
private theorem box12112_3_gram156_run32_eq : (box12112_3_gram156_run0.bind (run row12112Orientation.signs 32 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b832)) = box12112_3_gram156_run32 := by decide +kernel

private def box12112_3_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram156_run32.bind (run row12112Orientation.signs 5 0x10a3a163a3b2a682a852))).map Grid.toRows)
private def box12112_3_gram156_run64 : Option (Grid 12) := box12112_3_gram156_run64Rows.map Grid.ofRows
private theorem box12112_3_gram156_run64_eq : (box12112_3_gram156_run32.bind (run row12112Orientation.signs 5 0x10a3a163a3b2a682a852)) = box12112_3_gram156_run64 := by decide +kernel

private theorem box12112_3_gram156_run : box12112_3_gram150_right.bind (run row12112Orientation.signs 69 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b8326532b032a2b8b387a385b873b263b832b3875386a8b5b873b863b563b2635082b387b873b8635063b372653281325386b2767683728372638163863276838652) = box12112_3_gram156_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b8326532b032a2b8b387a385b873b263b832b3875386a8b5b873b863b563b2635082b387b873b8635063b372653281325386b2767683728372638163863276838652 box12112_3_gram156_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b832 box12112_3_gram156_run32_eq (box12112_3_gram156_run64_eq))

def box12112_3_gram156 : Tree 12 := .close 69 0x10a3a163a3b2a682a852a352a0526132a2312130a310a3b832b8a0b8b387a1875386a8b5a3b5a28586b382b3b873b563b263b063b832a7b8b3875386a8b586b3b873b563b263a052b8326532b032a2b8b387a385b873b263b832b3875386a8b5b873b863b563b2635082b387b873b8635063b372653281325386b2767683728372638163863276838652
private theorem box12112_3_gram156_checked : box12112_3_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram156_run (by decide +kernel)

def box12112_3_gram150 : Tree 12 := .split 5 0xb2635162653261326032 2 8 (-133535555458156) box12112_3_gram151 box12112_3_gram156
private theorem box12112_3_gram150_checked : box12112_3_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram150_run box12112_3_gram150_left_eq box12112_3_gram150_right_eq box12112_3_gram151_checked box12112_3_gram156_checked

def box12112_3_gram136 : Tree 12 := .split 1 0x2130 3 6 (-13577571635840) box12112_3_gram137 box12112_3_gram150
theorem box12112_3_gram136_checked : box12112_3_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram136_run box12112_3_gram136_left_eq box12112_3_gram136_right_eq box12112_3_gram137_checked box12112_3_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
