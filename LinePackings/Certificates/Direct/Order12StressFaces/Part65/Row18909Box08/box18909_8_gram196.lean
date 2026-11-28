module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram195_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_8_gram196_run0 : Option (Grid 12) := box18909_8_gram196_run0Rows.map Grid.ofRows
private theorem box18909_8_gram196_run0_eq : (box18909_8_gram195_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_8_gram196_run0 := by decide +kernel

private theorem box18909_8_gram196_run : box18909_8_gram195_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_8_gram196_run0 :=
  box18909_8_gram196_run0_eq

private def box18909_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_run0 0 0 5 9 (95748910484305) false).map Grid.toRows)
private def box18909_8_gram196_left : Option (Grid 12) := box18909_8_gram196_leftRows.map Grid.ofRows
private theorem box18909_8_gram196_left_eq : splitChild? row18909Orientation.signs box18909_8_gram196_run0 0 0 5 9 (95748910484305) false = box18909_8_gram196_left := by decide +kernel

private def box18909_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_run0 0 0 5 9 (95748910484305) true).map Grid.toRows)
private def box18909_8_gram196_right : Option (Grid 12) := box18909_8_gram196_rightRows.map Grid.ofRows
private theorem box18909_8_gram196_right_eq : splitChild? row18909Orientation.signs box18909_8_gram196_run0 0 0 5 9 (95748910484305) true = box18909_8_gram196_right := by decide +kernel

private theorem box18909_8_gram197_run : box18909_8_gram196_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram196_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram196_left

private def box18909_8_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_left 0 0 1 9 (110362719356035) false).map Grid.toRows)
private def box18909_8_gram197_left : Option (Grid 12) := box18909_8_gram197_leftRows.map Grid.ofRows
private theorem box18909_8_gram197_left_eq : splitChild? row18909Orientation.signs box18909_8_gram196_left 0 0 1 9 (110362719356035) false = box18909_8_gram197_left := by decide +kernel

private def box18909_8_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_left 0 0 1 9 (110362719356035) true).map Grid.toRows)
private def box18909_8_gram197_right : Option (Grid 12) := box18909_8_gram197_rightRows.map Grid.ofRows
private theorem box18909_8_gram197_right_eq : splitChild? row18909Orientation.signs box18909_8_gram196_left 0 0 1 9 (110362719356035) true = box18909_8_gram197_right := by decide +kernel

private def box18909_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram197_left.bind (run row18909Orientation.signs 12 0x605243515021639021303210619421535491539143919051))).map Grid.toRows)
private def box18909_8_gram198_run0 : Option (Grid 12) := box18909_8_gram198_run0Rows.map Grid.ofRows
private theorem box18909_8_gram198_run0_eq : (box18909_8_gram197_left.bind (run row18909Orientation.signs 12 0x605243515021639021303210619421535491539143919051)) = box18909_8_gram198_run0 := by decide +kernel

private theorem box18909_8_gram198_run : box18909_8_gram197_left.bind (run row18909Orientation.signs 12 0x605243515021639021303210619421535491539143919051) = box18909_8_gram198_run0 :=
  box18909_8_gram198_run0_eq

private def box18909_8_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram198_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18909_8_gram198_left : Option (Grid 12) := box18909_8_gram198_leftRows.map Grid.ofRows
private theorem box18909_8_gram198_left_eq : splitChild? row18909Orientation.signs box18909_8_gram198_run0 0 0 3 9 (-91561698861648) false = box18909_8_gram198_left := by decide +kernel

private def box18909_8_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram198_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18909_8_gram198_right : Option (Grid 12) := box18909_8_gram198_rightRows.map Grid.ofRows
private theorem box18909_8_gram198_right_eq : splitChild? row18909Orientation.signs box18909_8_gram198_run0 0 0 3 9 (-91561698861648) true = box18909_8_gram198_right := by decide +kernel

private def box18909_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram198_left.bind (run row18909Orientation.signs 13 0x5042543250314031429664539253653263915391439195314231))).map Grid.toRows)
private def box18909_8_gram199_run0 : Option (Grid 12) := box18909_8_gram199_run0Rows.map Grid.ofRows
private theorem box18909_8_gram199_run0_eq : (box18909_8_gram198_left.bind (run row18909Orientation.signs 13 0x5042543250314031429664539253653263915391439195314231)) = box18909_8_gram199_run0 := by decide +kernel

private theorem box18909_8_gram199_run : box18909_8_gram198_left.bind (run row18909Orientation.signs 13 0x5042543250314031429664539253653263915391439195314231) = box18909_8_gram199_run0 :=
  box18909_8_gram199_run0_eq

def box18909_8_gram199 : Tree 12 := .close 13 0x5042543250314031429664539253653263915391439195314231
private theorem box18909_8_gram199_checked : box18909_8_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram198_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram199_run (by decide +kernel)

private def box18909_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram198_right.bind (run row18909Orientation.signs 28 0x6532659163213210219663956195619464536152653263916390321061946453605265325031639021303210659392532153539190316390))).map Grid.toRows)
private def box18909_8_gram200_run0 : Option (Grid 12) := box18909_8_gram200_run0Rows.map Grid.ofRows
private theorem box18909_8_gram200_run0_eq : (box18909_8_gram198_right.bind (run row18909Orientation.signs 28 0x6532659163213210219663956195619464536152653263916390321061946453605265325031639021303210659392532153539190316390)) = box18909_8_gram200_run0 := by decide +kernel

private theorem box18909_8_gram200_run : box18909_8_gram198_right.bind (run row18909Orientation.signs 28 0x6532659163213210219663956195619464536152653263916390321061946453605265325031639021303210659392532153539190316390) = box18909_8_gram200_run0 :=
  box18909_8_gram200_run0_eq

def box18909_8_gram200 : Tree 12 := .close 28 0x6532659163213210219663956195619464536152653263916390321061946453605265325031639021303210659392532153539190316390
private theorem box18909_8_gram200_checked : box18909_8_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram198_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram200_run (by decide +kernel)

def box18909_8_gram198 : Tree 12 := .split 12 0x605243515021639021303210619421535491539143919051 3 9 (-91561698861648) box18909_8_gram199 box18909_8_gram200
private theorem box18909_8_gram198_checked : box18909_8_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram197_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram198_run box18909_8_gram198_left_eq box18909_8_gram198_right_eq box18909_8_gram199_checked box18909_8_gram200_checked

private def box18909_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram197_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_8_gram201_run0 : Option (Grid 12) := box18909_8_gram201_run0Rows.map Grid.ofRows
private theorem box18909_8_gram201_run0_eq : (box18909_8_gram197_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_8_gram201_run0 := by decide +kernel

private theorem box18909_8_gram201_run : box18909_8_gram197_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_8_gram201_run0 :=
  box18909_8_gram201_run0_eq

def box18909_8_gram201 : Tree 12 := .close 1 0x9531
private theorem box18909_8_gram201_checked : box18909_8_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram197_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram201_run (by decide +kernel)

def box18909_8_gram197 : Tree 12 := .split 0 0x0 1 9 (110362719356035) box18909_8_gram198 box18909_8_gram201
private theorem box18909_8_gram197_checked : box18909_8_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram196_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram197_run box18909_8_gram197_left_eq box18909_8_gram197_right_eq box18909_8_gram198_checked box18909_8_gram201_checked

private theorem box18909_8_gram202_run : box18909_8_gram196_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram196_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram196_right

private def box18909_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_right 0 0 1 9 (110982155991281) false).map Grid.toRows)
private def box18909_8_gram202_left : Option (Grid 12) := box18909_8_gram202_leftRows.map Grid.ofRows
private theorem box18909_8_gram202_left_eq : splitChild? row18909Orientation.signs box18909_8_gram196_right 0 0 1 9 (110982155991281) false = box18909_8_gram202_left := by decide +kernel

private def box18909_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram196_right 0 0 1 9 (110982155991281) true).map Grid.toRows)
private def box18909_8_gram202_right : Option (Grid 12) := box18909_8_gram202_rightRows.map Grid.ofRows
private theorem box18909_8_gram202_right_eq : splitChild? row18909Orientation.signs box18909_8_gram196_right 0 0 1 9 (110982155991281) true = box18909_8_gram202_right := by decide +kernel

private def box18909_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram202_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051))).map Grid.toRows)
private def box18909_8_gram203_run0 : Option (Grid 12) := box18909_8_gram203_run0Rows.map Grid.ofRows
private theorem box18909_8_gram203_run0_eq : (box18909_8_gram202_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051)) = box18909_8_gram203_run0 := by decide +kernel

private theorem box18909_8_gram203_run : box18909_8_gram202_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051) = box18909_8_gram203_run0 :=
  box18909_8_gram203_run0_eq

private def box18909_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram203_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18909_8_gram203_left : Option (Grid 12) := box18909_8_gram203_leftRows.map Grid.ofRows
private theorem box18909_8_gram203_left_eq : splitChild? row18909Orientation.signs box18909_8_gram203_run0 0 0 3 9 (-91561698861648) false = box18909_8_gram203_left := by decide +kernel

private def box18909_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram203_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18909_8_gram203_right : Option (Grid 12) := box18909_8_gram203_rightRows.map Grid.ofRows
private theorem box18909_8_gram203_right_eq : splitChild? row18909Orientation.signs box18909_8_gram203_run0 0 0 3 9 (-91561698861648) true = box18909_8_gram203_right := by decide +kernel

private def box18909_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram203_left.bind (run row18909Orientation.signs 14 0x619464532153653263906052503153417230a3976395709343919031))).map Grid.toRows)
private def box18909_8_gram204_run0 : Option (Grid 12) := box18909_8_gram204_run0Rows.map Grid.ofRows
private theorem box18909_8_gram204_run0_eq : (box18909_8_gram203_left.bind (run row18909Orientation.signs 14 0x619464532153653263906052503153417230a3976395709343919031)) = box18909_8_gram204_run0 := by decide +kernel

private theorem box18909_8_gram204_run : box18909_8_gram203_left.bind (run row18909Orientation.signs 14 0x619464532153653263906052503153417230a3976395709343919031) = box18909_8_gram204_run0 :=
  box18909_8_gram204_run0_eq

private def box18909_8_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram204_run0 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram204_left : Option (Grid 12) := box18909_8_gram204_leftRows.map Grid.ofRows
private theorem box18909_8_gram204_left_eq : splitChild? row18909Orientation.signs box18909_8_gram204_run0 0 0 5 9 (113056292284186) false = box18909_8_gram204_left := by decide +kernel

private def box18909_8_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram204_run0 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram204_right : Option (Grid 12) := box18909_8_gram204_rightRows.map Grid.ofRows
private theorem box18909_8_gram204_right_eq : splitChild? row18909Orientation.signs box18909_8_gram204_run0 0 0 5 9 (113056292284186) true = box18909_8_gram204_right := by decide +kernel

private def box18909_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram204_left.bind (run row18909Orientation.signs 24 0x605265916031639561959165619465326391645150316395619561946453615265326390321060935491639153919051))).map Grid.toRows)
private def box18909_8_gram205_run0 : Option (Grid 12) := box18909_8_gram205_run0Rows.map Grid.ofRows
private theorem box18909_8_gram205_run0_eq : (box18909_8_gram204_left.bind (run row18909Orientation.signs 24 0x605265916031639561959165619465326391645150316395619561946453615265326390321060935491639153919051)) = box18909_8_gram205_run0 := by decide +kernel

private theorem box18909_8_gram205_run : box18909_8_gram204_left.bind (run row18909Orientation.signs 24 0x605265916031639561959165619465326391645150316395619561946453615265326390321060935491639153919051) = box18909_8_gram205_run0 :=
  box18909_8_gram205_run0_eq

def box18909_8_gram205 : Tree 12 := .close 24 0x605265916031639561959165619465326391645150316395619561946453615265326390321060935491639153919051
private theorem box18909_8_gram205_checked : box18909_8_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram204_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram205_run (by decide +kernel)

private def box18909_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram204_right.bind (run row18909Orientation.signs 32 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a03150316390539772a5a395a195a9756194a29372936093645392536152653275a16391a971639021303210a097a395a195a9756194759360936453215354916391905121303210))).map Grid.toRows)
private def box18909_8_gram206_run0 : Option (Grid 12) := box18909_8_gram206_run0Rows.map Grid.ofRows
private theorem box18909_8_gram206_run0_eq : (box18909_8_gram204_right.bind (run row18909Orientation.signs 32 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a03150316390539772a5a395a195a9756194a29372936093645392536152653275a16391a971639021303210a097a395a195a9756194759360936453215354916391905121303210)) = box18909_8_gram206_run0 := by decide +kernel

private def box18909_8_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram206_run0.bind (run row18909Orientation.signs 32 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a031503163905397))).map Grid.toRows)
private def box18909_8_gram206_run32 : Option (Grid 12) := box18909_8_gram206_run32Rows.map Grid.ofRows
private theorem box18909_8_gram206_run32_eq : (box18909_8_gram206_run0.bind (run row18909Orientation.signs 32 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a031503163905397)) = box18909_8_gram206_run32 := by decide +kernel

private def box18909_8_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram206_run32.bind (run row18909Orientation.signs 15 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052))).map Grid.toRows)
private def box18909_8_gram206_run64 : Option (Grid 12) := box18909_8_gram206_run64Rows.map Grid.ofRows
private theorem box18909_8_gram206_run64_eq : (box18909_8_gram206_run32.bind (run row18909Orientation.signs 15 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052)) = box18909_8_gram206_run64 := by decide +kernel

private theorem box18909_8_gram206_run : box18909_8_gram204_right.bind (run row18909Orientation.signs 79 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a03150316390539772a5a395a195a9756194a29372936093645392536152653275a16391a971639021303210a097a395a195a9756194759360936453215354916391905121303210) = box18909_8_gram206_run64 :=
  run_from_eq row18909Orientation.signs 32 47 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a03150316390539772a5a395a195a9756194a29372936093645392536152653275a16391a971639021303210a097a395a195a9756194759360936453215354916391905121303210 box18909_8_gram206_run0_eq (run_from_eq row18909Orientation.signs 32 15 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a031503163905397 box18909_8_gram206_run32_eq (box18909_8_gram206_run64_eq))

def box18909_8_gram206 : Tree 12 := .close 79 0xa06260a1a671a261a061a031a6107610a1956194a97364536152a0526052653270a1a69176916391a2716051a031503163902130a3103210539772a5a19561947293a95392532153a0526052653275a1a27164516051a03150316390539772a5a395a195a9756194a29372936093645392536152653275a16391a971639021303210a097a395a195a9756194759360936453215354916391905121303210
private theorem box18909_8_gram206_checked : box18909_8_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram204_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram206_run (by decide +kernel)

def box18909_8_gram204 : Tree 12 := .split 14 0x619464532153653263906052503153417230a3976395709343919031 5 9 (113056292284186) box18909_8_gram205 box18909_8_gram206
private theorem box18909_8_gram204_checked : box18909_8_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram203_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram204_run box18909_8_gram204_left_eq box18909_8_gram204_right_eq box18909_8_gram205_checked box18909_8_gram206_checked

private theorem box18909_8_gram207_run : box18909_8_gram203_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram203_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram203_right

private def box18909_8_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram203_right 0 0 5 9 (113056292284186) false).map Grid.toRows)
private def box18909_8_gram207_left : Option (Grid 12) := box18909_8_gram207_leftRows.map Grid.ofRows
private theorem box18909_8_gram207_left_eq : splitChild? row18909Orientation.signs box18909_8_gram203_right 0 0 5 9 (113056292284186) false = box18909_8_gram207_left := by decide +kernel

private def box18909_8_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram203_right 0 0 5 9 (113056292284186) true).map Grid.toRows)
private def box18909_8_gram207_right : Option (Grid 12) := box18909_8_gram207_rightRows.map Grid.ofRows
private theorem box18909_8_gram207_right_eq : splitChild? row18909Orientation.signs box18909_8_gram203_right 0 0 5 9 (113056292284186) true = box18909_8_gram207_right := by decide +kernel

private def box18909_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram207_left.bind (run row18909Orientation.signs 15 0x619464536532639161946453653263916194645365326390639554919051))).map Grid.toRows)
private def box18909_8_gram208_run0 : Option (Grid 12) := box18909_8_gram208_run0Rows.map Grid.ofRows
private theorem box18909_8_gram208_run0_eq : (box18909_8_gram207_left.bind (run row18909Orientation.signs 15 0x619464536532639161946453653263916194645365326390639554919051)) = box18909_8_gram208_run0 := by decide +kernel

private theorem box18909_8_gram208_run : box18909_8_gram207_left.bind (run row18909Orientation.signs 15 0x619464536532639161946453653263916194645365326390639554919051) = box18909_8_gram208_run0 :=
  box18909_8_gram208_run0_eq

private def box18909_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram208_run0 0 0 1 9 (96932622841031) false).map Grid.toRows)
private def box18909_8_gram208_left : Option (Grid 12) := box18909_8_gram208_leftRows.map Grid.ofRows
private theorem box18909_8_gram208_left_eq : splitChild? row18909Orientation.signs box18909_8_gram208_run0 0 0 1 9 (96932622841031) false = box18909_8_gram208_left := by decide +kernel

private def box18909_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram208_run0 0 0 1 9 (96932622841031) true).map Grid.toRows)
private def box18909_8_gram208_right : Option (Grid 12) := box18909_8_gram208_rightRows.map Grid.ofRows
private theorem box18909_8_gram208_right_eq : splitChild? row18909Orientation.signs box18909_8_gram208_run0 0 0 1 9 (96932622841031) true = box18909_8_gram208_right := by decide +kernel

private def box18909_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram208_left.bind (run row18909Orientation.signs 28 0x5421213032104296219661956194925342536532639192616451534163902130321021966194645392536152653254916391539143919051))).map Grid.toRows)
private def box18909_8_gram209_run0 : Option (Grid 12) := box18909_8_gram209_run0Rows.map Grid.ofRows
private theorem box18909_8_gram209_run0_eq : (box18909_8_gram208_left.bind (run row18909Orientation.signs 28 0x5421213032104296219661956194925342536532639192616451534163902130321021966194645392536152653254916391539143919051)) = box18909_8_gram209_run0 := by decide +kernel

private theorem box18909_8_gram209_run : box18909_8_gram208_left.bind (run row18909Orientation.signs 28 0x5421213032104296219661956194925342536532639192616451534163902130321021966194645392536152653254916391539143919051) = box18909_8_gram209_run0 :=
  box18909_8_gram209_run0_eq

def box18909_8_gram209 : Tree 12 := .close 28 0x5421213032104296219661956194925342536532639192616451534163902130321021966194645392536152653254916391539143919051
private theorem box18909_8_gram209_checked : box18909_8_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram208_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram209_run (by decide +kernel)

private def box18909_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram208_right.bind (run row18909Orientation.signs 12 0x605265916051503161946453615265325491639153914391))).map Grid.toRows)
private def box18909_8_gram210_run0 : Option (Grid 12) := box18909_8_gram210_run0Rows.map Grid.ofRows
private theorem box18909_8_gram210_run0_eq : (box18909_8_gram208_right.bind (run row18909Orientation.signs 12 0x605265916051503161946453615265325491639153914391)) = box18909_8_gram210_run0 := by decide +kernel

private theorem box18909_8_gram210_run : box18909_8_gram208_right.bind (run row18909Orientation.signs 12 0x605265916051503161946453615265325491639153914391) = box18909_8_gram210_run0 :=
  box18909_8_gram210_run0_eq

def box18909_8_gram210 : Tree 12 := .close 12 0x605265916051503161946453615265325491639153914391
private theorem box18909_8_gram210_checked : box18909_8_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram208_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram210_run (by decide +kernel)

def box18909_8_gram208 : Tree 12 := .split 15 0x619464536532639161946453653263916194645365326390639554919051 1 9 (96932622841031) box18909_8_gram209 box18909_8_gram210
private theorem box18909_8_gram208_checked : box18909_8_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram207_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram208_run box18909_8_gram208_left_eq box18909_8_gram208_right_eq box18909_8_gram209_checked box18909_8_gram210_checked

private def box18909_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram207_right.bind (run row18909Orientation.signs 6 0xa195a97575a16395a1957593))).map Grid.toRows)
private def box18909_8_gram211_run0 : Option (Grid 12) := box18909_8_gram211_run0Rows.map Grid.ofRows
private theorem box18909_8_gram211_run0_eq : (box18909_8_gram207_right.bind (run row18909Orientation.signs 6 0xa195a97575a16395a1957593)) = box18909_8_gram211_run0 := by decide +kernel

private theorem box18909_8_gram211_run : box18909_8_gram207_right.bind (run row18909Orientation.signs 6 0xa195a97575a16395a1957593) = box18909_8_gram211_run0 :=
  box18909_8_gram211_run0_eq

private def box18909_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram211_run0 0 0 1 9 (96932622841031) false).map Grid.toRows)
private def box18909_8_gram211_left : Option (Grid 12) := box18909_8_gram211_leftRows.map Grid.ofRows
private theorem box18909_8_gram211_left_eq : splitChild? row18909Orientation.signs box18909_8_gram211_run0 0 0 1 9 (96932622841031) false = box18909_8_gram211_left := by decide +kernel

private def box18909_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram211_run0 0 0 1 9 (96932622841031) true).map Grid.toRows)
private def box18909_8_gram211_right : Option (Grid 12) := box18909_8_gram211_rightRows.map Grid.ofRows
private theorem box18909_8_gram211_right_eq : splitChild? row18909Orientation.signs box18909_8_gram211_run0 0 0 1 9 (96932622841031) true = box18909_8_gram211_right := by decide +kernel

private def box18909_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram211_left.bind (run row18909Orientation.signs 32 0x9162615265329261639021303210219692a5619461526052653264a1a691a4916391a971a951a251905150315397a195619464536152653275a1a971a4516390a195719354914391a9719031))).map Grid.toRows)
private def box18909_8_gram212_run0 : Option (Grid 12) := box18909_8_gram212_run0Rows.map Grid.ofRows
private theorem box18909_8_gram212_run0_eq : (box18909_8_gram211_left.bind (run row18909Orientation.signs 32 0x9162615265329261639021303210219692a5619461526052653264a1a691a4916391a971a951a251905150315397a195619464536152653275a1a971a4516390a195719354914391a9719031)) = box18909_8_gram212_run0 := by decide +kernel

private def box18909_8_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram212_run0.bind (run row18909Orientation.signs 6 0x916261526532926163902130))).map Grid.toRows)
private def box18909_8_gram212_run32 : Option (Grid 12) := box18909_8_gram212_run32Rows.map Grid.ofRows
private theorem box18909_8_gram212_run32_eq : (box18909_8_gram212_run0.bind (run row18909Orientation.signs 6 0x916261526532926163902130)) = box18909_8_gram212_run32 := by decide +kernel

private theorem box18909_8_gram212_run : box18909_8_gram211_left.bind (run row18909Orientation.signs 38 0x9162615265329261639021303210219692a5619461526052653264a1a691a4916391a971a951a251905150315397a195619464536152653275a1a971a4516390a195719354914391a9719031) = box18909_8_gram212_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x9162615265329261639021303210219692a5619461526052653264a1a691a4916391a971a951a251905150315397a195619464536152653275a1a971a4516390a195719354914391a9719031 box18909_8_gram212_run0_eq (box18909_8_gram212_run32_eq)

def box18909_8_gram212 : Tree 12 := .close 38 0x9162615265329261639021303210219692a5619461526052653264a1a691a4916391a971a951a251905150315397a195619464536152653275a1a971a4516390a195719354914391a9719031
private theorem box18909_8_gram212_checked : box18909_8_gram212.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram211_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram212_run (by decide +kernel)

private def box18909_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram211_right.bind (run row18909Orientation.signs 27 0x605265916051619550626532605163906194605265326391645160515031619464536152653253416390639554915391439190519031))).map Grid.toRows)
private def box18909_8_gram213_run0 : Option (Grid 12) := box18909_8_gram213_run0Rows.map Grid.ofRows
private theorem box18909_8_gram213_run0_eq : (box18909_8_gram211_right.bind (run row18909Orientation.signs 27 0x605265916051619550626532605163906194605265326391645160515031619464536152653253416390639554915391439190519031)) = box18909_8_gram213_run0 := by decide +kernel

private theorem box18909_8_gram213_run : box18909_8_gram211_right.bind (run row18909Orientation.signs 27 0x605265916051619550626532605163906194605265326391645160515031619464536152653253416390639554915391439190519031) = box18909_8_gram213_run0 :=
  box18909_8_gram213_run0_eq

def box18909_8_gram213 : Tree 12 := .close 27 0x605265916051619550626532605163906194605265326391645160515031619464536152653253416390639554915391439190519031
private theorem box18909_8_gram213_checked : box18909_8_gram213.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram211_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram213_run (by decide +kernel)

def box18909_8_gram211 : Tree 12 := .split 6 0xa195a97575a16395a1957593 1 9 (96932622841031) box18909_8_gram212 box18909_8_gram213
private theorem box18909_8_gram211_checked : box18909_8_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram207_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram211_run box18909_8_gram211_left_eq box18909_8_gram211_right_eq box18909_8_gram212_checked box18909_8_gram213_checked

def box18909_8_gram207 : Tree 12 := .split 0 0x0 5 9 (113056292284186) box18909_8_gram208 box18909_8_gram211
private theorem box18909_8_gram207_checked : box18909_8_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram203_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram207_run box18909_8_gram207_left_eq box18909_8_gram207_right_eq box18909_8_gram208_checked box18909_8_gram211_checked

def box18909_8_gram203 : Tree 12 := .split 6 0x435175416594549143919051 3 9 (-91561698861648) box18909_8_gram204 box18909_8_gram207
private theorem box18909_8_gram203_checked : box18909_8_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram202_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram203_run box18909_8_gram203_left_eq box18909_8_gram203_right_eq box18909_8_gram204_checked box18909_8_gram207_checked

private def box18909_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram202_right.bind (run row18909Orientation.signs 32 0x60526532659160515031639061303210619460949174645360526532749163919351905153419031503140316390213061946094917464532153605265327491549143919351435190515341903150314031639032106395917421536052749154914391935143519051534190315031659471949174749154915391439193519531))).map Grid.toRows)
private def box18909_8_gram214_run0 : Option (Grid 12) := box18909_8_gram214_run0Rows.map Grid.ofRows
private theorem box18909_8_gram214_run0_eq : (box18909_8_gram202_right.bind (run row18909Orientation.signs 32 0x60526532659160515031639061303210619460949174645360526532749163919351905153419031503140316390213061946094917464532153605265327491549143919351435190515341903150314031639032106395917421536052749154914391935143519051534190315031659471949174749154915391439193519531)) = box18909_8_gram214_run0 := by decide +kernel

private def box18909_8_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram214_run0.bind (run row18909Orientation.signs 32 0x605265326591605150316390613032106194609491746453605265327491639193519051534190315031403163902130619460949174645321536052653274915491))).map Grid.toRows)
private def box18909_8_gram214_run32 : Option (Grid 12) := box18909_8_gram214_run32Rows.map Grid.ofRows
private theorem box18909_8_gram214_run32_eq : (box18909_8_gram214_run0.bind (run row18909Orientation.signs 32 0x605265326591605150316390613032106194609491746453605265327491639193519051534190315031403163902130619460949174645321536052653274915491)) = box18909_8_gram214_run32 := by decide +kernel

private def box18909_8_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram214_run32.bind (run row18909Orientation.signs 1 0x6052))).map Grid.toRows)
private def box18909_8_gram214_run64 : Option (Grid 12) := box18909_8_gram214_run64Rows.map Grid.ofRows
private theorem box18909_8_gram214_run64_eq : (box18909_8_gram214_run32.bind (run row18909Orientation.signs 1 0x6052)) = box18909_8_gram214_run64 := by decide +kernel

private theorem box18909_8_gram214_run : box18909_8_gram202_right.bind (run row18909Orientation.signs 65 0x60526532659160515031639061303210619460949174645360526532749163919351905153419031503140316390213061946094917464532153605265327491549143919351435190515341903150314031639032106395917421536052749154914391935143519051534190315031659471949174749154915391439193519531) = box18909_8_gram214_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x60526532659160515031639061303210619460949174645360526532749163919351905153419031503140316390213061946094917464532153605265327491549143919351435190515341903150314031639032106395917421536052749154914391935143519051534190315031659471949174749154915391439193519531 box18909_8_gram214_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x605265326591605150316390613032106194609491746453605265327491639193519051534190315031403163902130619460949174645321536052653274915491 box18909_8_gram214_run32_eq (box18909_8_gram214_run64_eq))

def box18909_8_gram214 : Tree 12 := .close 65 0x60526532659160515031639061303210619460949174645360526532749163919351905153419031503140316390213061946094917464532153605265327491549143919351435190515341903150314031639032106395917421536052749154914391935143519051534190315031659471949174749154915391439193519531
private theorem box18909_8_gram214_checked : box18909_8_gram214.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram214_run (by decide +kernel)

def box18909_8_gram202 : Tree 12 := .split 0 0x0 1 9 (110982155991281) box18909_8_gram203 box18909_8_gram214
private theorem box18909_8_gram202_checked : box18909_8_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram196_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram202_run box18909_8_gram202_left_eq box18909_8_gram202_right_eq box18909_8_gram203_checked box18909_8_gram214_checked

def box18909_8_gram196 : Tree 12 := .split 1 0x6397 5 9 (95748910484305) box18909_8_gram197 box18909_8_gram202
theorem box18909_8_gram196_checked : box18909_8_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram195_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram196_run box18909_8_gram196_left_eq box18909_8_gram196_right_eq box18909_8_gram197_checked box18909_8_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
