module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram196_left.bind (run row18909Orientation.signs 10 0x9174749191747491917465927491917492539532))).map Grid.toRows)
private def box18909_3_gram197_run0 : Option (Grid 12) := box18909_3_gram197_run0Rows.map Grid.ofRows
private theorem box18909_3_gram197_run0_eq : (box18909_3_gram196_left.bind (run row18909Orientation.signs 10 0x9174749191747491917465927491917492539532)) = box18909_3_gram197_run0 := by decide +kernel

private theorem box18909_3_gram197_run : box18909_3_gram196_left.bind (run row18909Orientation.signs 10 0x9174749191747491917465927491917492539532) = box18909_3_gram197_run0 :=
  box18909_3_gram197_run0_eq

private def box18909_3_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram197_run0 0 0 5 9 (163324995759257) false).map Grid.toRows)
private def box18909_3_gram197_left : Option (Grid 12) := box18909_3_gram197_leftRows.map Grid.ofRows
private theorem box18909_3_gram197_left_eq : splitChild? row18909Orientation.signs box18909_3_gram197_run0 0 0 5 9 (163324995759257) false = box18909_3_gram197_left := by decide +kernel

private def box18909_3_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram197_run0 0 0 5 9 (163324995759257) true).map Grid.toRows)
private def box18909_3_gram197_right : Option (Grid 12) := box18909_3_gram197_rightRows.map Grid.ofRows
private theorem box18909_3_gram197_right_eq : splitChild? row18909Orientation.signs box18909_3_gram197_run0 0 0 5 9 (163324995759257) true = box18909_3_gram197_right := by decide +kernel

private def box18909_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram197_left.bind (run row18909Orientation.signs 3 0x639570939051))).map Grid.toRows)
private def box18909_3_gram198_run0 : Option (Grid 12) := box18909_3_gram198_run0Rows.map Grid.ofRows
private theorem box18909_3_gram198_run0_eq : (box18909_3_gram197_left.bind (run row18909Orientation.signs 3 0x639570939051)) = box18909_3_gram198_run0 := by decide +kernel

private theorem box18909_3_gram198_run : box18909_3_gram197_left.bind (run row18909Orientation.signs 3 0x639570939051) = box18909_3_gram198_run0 :=
  box18909_3_gram198_run0_eq

private def box18909_3_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram198_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram198_left : Option (Grid 12) := box18909_3_gram198_leftRows.map Grid.ofRows
private theorem box18909_3_gram198_left_eq : splitChild? row18909Orientation.signs box18909_3_gram198_run0 0 0 1 9 (109769308644660) false = box18909_3_gram198_left := by decide +kernel

private def box18909_3_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram198_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram198_right : Option (Grid 12) := box18909_3_gram198_rightRows.map Grid.ofRows
private theorem box18909_3_gram198_right_eq : splitChild? row18909Orientation.signs box18909_3_gram198_run0 0 0 1 9 (109769308644660) true = box18909_3_gram198_right := by decide +kernel

private def box18909_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram198_left.bind (run row18909Orientation.signs 21 0xa397a195a293a971a951a397a195a971a195a951a321a495a195a291a971a471a951a19575915491a971))).map Grid.toRows)
private def box18909_3_gram199_run0 : Option (Grid 12) := box18909_3_gram199_run0Rows.map Grid.ofRows
private theorem box18909_3_gram199_run0_eq : (box18909_3_gram198_left.bind (run row18909Orientation.signs 21 0xa397a195a293a971a951a397a195a971a195a951a321a495a195a291a971a471a951a19575915491a971)) = box18909_3_gram199_run0 := by decide +kernel

private theorem box18909_3_gram199_run : box18909_3_gram198_left.bind (run row18909Orientation.signs 21 0xa397a195a293a971a951a397a195a971a195a951a321a495a195a291a971a471a951a19575915491a971) = box18909_3_gram199_run0 :=
  box18909_3_gram199_run0_eq

private def box18909_3_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram199_run0 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram199_left : Option (Grid 12) := box18909_3_gram199_leftRows.map Grid.ofRows
private theorem box18909_3_gram199_left_eq : splitChild? row18909Orientation.signs box18909_3_gram199_run0 0 0 3 9 (-87492275760244) false = box18909_3_gram199_left := by decide +kernel

private def box18909_3_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram199_run0 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram199_right : Option (Grid 12) := box18909_3_gram199_rightRows.map Grid.ofRows
private theorem box18909_3_gram199_right_eq : splitChild? row18909Orientation.signs box18909_3_gram199_run0 0 0 3 9 (-87492275760244) true = box18909_3_gram199_right := by decide +kernel

private def box18909_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram199_left.bind (run row18909Orientation.signs 4 0x312032a5a231a397))).map Grid.toRows)
private def box18909_3_gram200_run0 : Option (Grid 12) := box18909_3_gram200_run0Rows.map Grid.ofRows
private theorem box18909_3_gram200_run0_eq : (box18909_3_gram199_left.bind (run row18909Orientation.signs 4 0x312032a5a231a397)) = box18909_3_gram200_run0 := by decide +kernel

private theorem box18909_3_gram200_run : box18909_3_gram199_left.bind (run row18909Orientation.signs 4 0x312032a5a231a397) = box18909_3_gram200_run0 :=
  box18909_3_gram200_run0_eq

def box18909_3_gram200 : Tree 12 := .close 4 0x312032a5a231a397
private theorem box18909_3_gram200_checked : box18909_3_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram199_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram200_run (by decide +kernel)

private def box18909_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram199_right.bind (run row18909Orientation.signs 32 0xa397a951a031a195a973a352a052a491a271a39772a5a195a973a35275a1a271a95172a5a195a973a352a271a39772a5a195a29372936152653275a17291725163907593a093a0739253a352a971a9519031))).map Grid.toRows)
private def box18909_3_gram201_run0 : Option (Grid 12) := box18909_3_gram201_run0Rows.map Grid.ofRows
private theorem box18909_3_gram201_run0_eq : (box18909_3_gram199_right.bind (run row18909Orientation.signs 32 0xa397a951a031a195a973a352a052a491a271a39772a5a195a973a35275a1a271a95172a5a195a973a352a271a39772a5a195a29372936152653275a17291725163907593a093a0739253a352a971a9519031)) = box18909_3_gram201_run0 := by decide +kernel

private def box18909_3_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram201_run0.bind (run row18909Orientation.signs 9 0xa397a951a031a195a973a352a052a491a271))).map Grid.toRows)
private def box18909_3_gram201_run32 : Option (Grid 12) := box18909_3_gram201_run32Rows.map Grid.ofRows
private theorem box18909_3_gram201_run32_eq : (box18909_3_gram201_run0.bind (run row18909Orientation.signs 9 0xa397a951a031a195a973a352a052a491a271)) = box18909_3_gram201_run32 := by decide +kernel

private theorem box18909_3_gram201_run : box18909_3_gram199_right.bind (run row18909Orientation.signs 41 0xa397a951a031a195a973a352a052a491a271a39772a5a195a973a35275a1a271a95172a5a195a973a352a271a39772a5a195a29372936152653275a17291725163907593a093a0739253a352a971a9519031) = box18909_3_gram201_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0xa397a951a031a195a973a352a052a491a271a39772a5a195a973a35275a1a271a95172a5a195a973a352a271a39772a5a195a29372936152653275a17291725163907593a093a0739253a352a971a9519031 box18909_3_gram201_run0_eq (box18909_3_gram201_run32_eq)

private def box18909_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram201_run32 0 0 5 9 (145590208399609) false).map Grid.toRows)
private def box18909_3_gram201_left : Option (Grid 12) := box18909_3_gram201_leftRows.map Grid.ofRows
private theorem box18909_3_gram201_left_eq : splitChild? row18909Orientation.signs box18909_3_gram201_run32 0 0 5 9 (145590208399609) false = box18909_3_gram201_left := by decide +kernel

private def box18909_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram201_run32 0 0 5 9 (145590208399609) true).map Grid.toRows)
private def box18909_3_gram201_right : Option (Grid 12) := box18909_3_gram201_rightRows.map Grid.ofRows
private theorem box18909_3_gram201_right_eq : splitChild? row18909Orientation.signs box18909_3_gram201_run32 0 0 5 9 (145590208399609) true = box18909_3_gram201_right := by decide +kernel

private def box18909_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram201_left.bind (run row18909Orientation.signs 32 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1a691a9519051a031503164a0a480a310a3975397a1956152a0526052653275a140a1a691a491a971a271a951a031503163905397a1956195a9539051a480a840))).map Grid.toRows)
private def box18909_3_gram202_run0 : Option (Grid 12) := box18909_3_gram202_run0Rows.map Grid.ofRows
private theorem box18909_3_gram202_run0_eq : (box18909_3_gram201_left.bind (run row18909Orientation.signs 32 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1a691a9519051a031503164a0a480a310a3975397a1956152a0526052653275a140a1a691a491a971a271a951a031503163905397a1956195a9539051a480a840)) = box18909_3_gram202_run0 := by decide +kernel

private def box18909_3_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram202_run0.bind (run row18909Orientation.signs 24 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1))).map Grid.toRows)
private def box18909_3_gram202_run32 : Option (Grid 12) := box18909_3_gram202_run32Rows.map Grid.ofRows
private theorem box18909_3_gram202_run32_eq : (box18909_3_gram202_run0.bind (run row18909Orientation.signs 24 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1)) = box18909_3_gram202_run32 := by decide +kernel

private theorem box18909_3_gram202_run : box18909_3_gram201_left.bind (run row18909Orientation.signs 56 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1a691a9519051a031503164a0a480a310a3975397a1956152a0526052653275a140a1a691a491a971a271a951a031503163905397a1956195a9539051a480a840) = box18909_3_gram202_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1a691a9519051a031503164a0a480a310a3975397a1956152a0526052653275a140a1a691a491a971a271a951a031503163905397a1956195a9539051a480a840 box18909_3_gram202_run0_eq (box18909_3_gram202_run32_eq)

def box18909_3_gram202 : Tree 12 := .close 56 0x6310619461526052653264a163a160a15031a62161a0639021303210a397539732a5a1956194a973a2532153605275a1a691a9519051a031503164a0a480a310a3975397a1956152a0526052653275a140a1a691a491a971a271a951a031503163905397a1956195a9539051a480a840
private theorem box18909_3_gram202_checked : box18909_3_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram202_run (by decide +kernel)

private def box18909_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram201_right.bind (run row18909Orientation.signs 7 0x10a3a052a271a031a397a195a951))).map Grid.toRows)
private def box18909_3_gram203_run0 : Option (Grid 12) := box18909_3_gram203_run0Rows.map Grid.ofRows
private theorem box18909_3_gram203_run0_eq : (box18909_3_gram201_right.bind (run row18909Orientation.signs 7 0x10a3a052a271a031a397a195a951)) = box18909_3_gram203_run0 := by decide +kernel

private theorem box18909_3_gram203_run : box18909_3_gram201_right.bind (run row18909Orientation.signs 7 0x10a3a052a271a031a397a195a951) = box18909_3_gram203_run0 :=
  box18909_3_gram203_run0_eq

def box18909_3_gram203 : Tree 12 := .close 7 0x10a3a052a271a031a397a195a951
private theorem box18909_3_gram203_checked : box18909_3_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram201_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram203_run (by decide +kernel)

def box18909_3_gram201 : Tree 12 := .split 41 0xa397a951a031a195a973a352a052a491a271a39772a5a195a973a35275a1a271a95172a5a195a973a352a271a39772a5a195a29372936152653275a17291725163907593a093a0739253a352a971a9519031 5 9 (145590208399609) box18909_3_gram202 box18909_3_gram203
private theorem box18909_3_gram201_checked : box18909_3_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram199_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram201_run box18909_3_gram201_left_eq box18909_3_gram201_right_eq box18909_3_gram202_checked box18909_3_gram203_checked

def box18909_3_gram199 : Tree 12 := .split 21 0xa397a195a293a971a951a397a195a971a195a951a321a495a195a291a971a471a951a19575915491a971 3 9 (-87492275760244) box18909_3_gram200 box18909_3_gram201
private theorem box18909_3_gram199_checked : box18909_3_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram198_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram199_run box18909_3_gram199_left_eq box18909_3_gram199_right_eq box18909_3_gram200_checked box18909_3_gram201_checked

private def box18909_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram198_right.bind (run row18909Orientation.signs 32 0xa195a971a195759174914391a971435190514031a1959174a093749154914391a971a471a097a195917470937491a9714351905153419031a1959174749154914391a971a397a1958194719491747491a971))).map Grid.toRows)
private def box18909_3_gram204_run0 : Option (Grid 12) := box18909_3_gram204_run0Rows.map Grid.ofRows
private theorem box18909_3_gram204_run0_eq : (box18909_3_gram198_right.bind (run row18909Orientation.signs 32 0xa195a971a195759174914391a971435190514031a1959174a093749154914391a971a471a097a195917470937491a9714351905153419031a1959174749154914391a971a397a1958194719491747491a971)) = box18909_3_gram204_run0 := by decide +kernel

private def box18909_3_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram204_run0.bind (run row18909Orientation.signs 9 0xa195a971a195759174914391a97143519051))).map Grid.toRows)
private def box18909_3_gram204_run32 : Option (Grid 12) := box18909_3_gram204_run32Rows.map Grid.ofRows
private theorem box18909_3_gram204_run32_eq : (box18909_3_gram204_run0.bind (run row18909Orientation.signs 9 0xa195a971a195759174914391a97143519051)) = box18909_3_gram204_run32 := by decide +kernel

private theorem box18909_3_gram204_run : box18909_3_gram198_right.bind (run row18909Orientation.signs 41 0xa195a971a195759174914391a971435190514031a1959174a093749154914391a971a471a097a195917470937491a9714351905153419031a1959174749154914391a971a397a1958194719491747491a971) = box18909_3_gram204_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0xa195a971a195759174914391a971435190514031a1959174a093749154914391a971a471a097a195917470937491a9714351905153419031a1959174749154914391a971a397a1958194719491747491a971 box18909_3_gram204_run0_eq (box18909_3_gram204_run32_eq)

private def box18909_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram204_run32 0 0 3 9 (-87492275760244) false).map Grid.toRows)
private def box18909_3_gram204_left : Option (Grid 12) := box18909_3_gram204_leftRows.map Grid.ofRows
private theorem box18909_3_gram204_left_eq : splitChild? row18909Orientation.signs box18909_3_gram204_run32 0 0 3 9 (-87492275760244) false = box18909_3_gram204_left := by decide +kernel

private def box18909_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram204_run32 0 0 3 9 (-87492275760244) true).map Grid.toRows)
private def box18909_3_gram204_right : Option (Grid 12) := box18909_3_gram204_rightRows.map Grid.ofRows
private theorem box18909_3_gram204_right_eq : splitChild? row18909Orientation.signs box18909_3_gram204_run32 0 0 3 9 (-87492275760244) true = box18909_3_gram204_right := by decide +kernel

private def box18909_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram204_left.bind (run row18909Orientation.signs 10 0x32512130329772a57593a293925375a153919531))).map Grid.toRows)
private def box18909_3_gram205_run0 : Option (Grid 12) := box18909_3_gram205_run0Rows.map Grid.ofRows
private theorem box18909_3_gram205_run0_eq : (box18909_3_gram204_left.bind (run row18909Orientation.signs 10 0x32512130329772a57593a293925375a153919531)) = box18909_3_gram205_run0 := by decide +kernel

private theorem box18909_3_gram205_run : box18909_3_gram204_left.bind (run row18909Orientation.signs 10 0x32512130329772a57593a293925375a153919531) = box18909_3_gram205_run0 :=
  box18909_3_gram205_run0_eq

def box18909_3_gram205 : Tree 12 := .close 10 0x32512130329772a57593a293925375a153919531
private theorem box18909_3_gram205_checked : box18909_3_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram204_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram205_run (by decide +kernel)

private def box18909_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram204_right.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a052a271a07172a5a195a2937293925375a1a971729021303210a395a1957593b193819370932153a9719031))).map Grid.toRows)
private def box18909_3_gram206_run0 : Option (Grid 12) := box18909_3_gram206_run0Rows.map Grid.ofRows
private theorem box18909_3_gram206_run0_eq : (box18909_3_gram204_right.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a052a271a07172a5a195a2937293925375a1a971729021303210a395a1957593b193819370932153a9719031)) = box18909_3_gram206_run0 := by decide +kernel

private def box18909_3_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_run0.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195))).map Grid.toRows)
private def box18909_3_gram206_run32 : Option (Grid 12) := box18909_3_gram206_run32Rows.map Grid.ofRows
private theorem box18909_3_gram206_run32_eq : (box18909_3_gram206_run0.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195)) = box18909_3_gram206_run32 := by decide +kernel

private def box18909_3_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_run32.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a310))).map Grid.toRows)
private def box18909_3_gram206_run64 : Option (Grid 12) := box18909_3_gram206_run64Rows.map Grid.ofRows
private theorem box18909_3_gram206_run64_eq : (box18909_3_gram206_run32.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a310)) = box18909_3_gram206_run64 := by decide +kernel

private def box18909_3_gram206_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_run64.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271))).map Grid.toRows)
private def box18909_3_gram206_run96 : Option (Grid 12) := box18909_3_gram206_run96Rows.map Grid.ofRows
private theorem box18909_3_gram206_run96_eq : (box18909_3_gram206_run64.bind (run row18909Orientation.signs 32 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271)) = box18909_3_gram206_run96 := by decide +kernel

private def box18909_3_gram206_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_run96.bind (run row18909Orientation.signs 15 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5))).map Grid.toRows)
private def box18909_3_gram206_run128 : Option (Grid 12) := box18909_3_gram206_run128Rows.map Grid.ofRows
private theorem box18909_3_gram206_run128_eq : (box18909_3_gram206_run96.bind (run row18909Orientation.signs 15 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5)) = box18909_3_gram206_run128 := by decide +kernel

private theorem box18909_3_gram206_run : box18909_3_gram204_right.bind (run row18909Orientation.signs 143 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a052a271a07172a5a195a2937293925375a1a971729021303210a395a1957593b193819370932153a9719031) = box18909_3_gram206_run128 :=
  run_from_eq row18909Orientation.signs 32 111 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a052a271a07172a5a195a2937293925375a1a971729021303210a395a1957593b193819370932153a9719031 box18909_3_gram206_run0_eq (run_from_eq row18909Orientation.signs 32 79 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195 box18909_3_gram206_run32_eq (run_from_eq row18909Orientation.signs 32 47 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a310 box18909_3_gram206_run64_eq (run_from_eq row18909Orientation.signs 32 15 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271 box18909_3_gram206_run96_eq (box18909_3_gram206_run128_eq))))

private def box18909_3_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram206_run128 0 0 5 9 (145590208399609) false).map Grid.toRows)
private def box18909_3_gram206_left : Option (Grid 12) := box18909_3_gram206_leftRows.map Grid.ofRows
private theorem box18909_3_gram206_left_eq : splitChild? row18909Orientation.signs box18909_3_gram206_run128 0 0 5 9 (145590208399609) false = box18909_3_gram206_left := by decide +kernel

private def box18909_3_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram206_run128 0 0 5 9 (145590208399609) true).map Grid.toRows)
private def box18909_3_gram206_right : Option (Grid 12) := box18909_3_gram206_rightRows.map Grid.ofRows
private theorem box18909_3_gram206_right_eq : splitChild? row18909Orientation.signs box18909_3_gram206_run128 0 0 5 9 (145590208399609) true = box18909_3_gram206_right := by decide +kernel

private def box18909_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_left.bind (run row18909Orientation.signs 26 0xb084b0626052b471b27160515031539761946453b17261526532b7a175a172a1b27163906395a195b184b7a3b4a3605250719051))).map Grid.toRows)
private def box18909_3_gram207_run0 : Option (Grid 12) := box18909_3_gram207_run0Rows.map Grid.ofRows
private theorem box18909_3_gram207_run0_eq : (box18909_3_gram206_left.bind (run row18909Orientation.signs 26 0xb084b0626052b471b27160515031539761946453b17261526532b7a175a172a1b27163906395a195b184b7a3b4a3605250719051)) = box18909_3_gram207_run0 := by decide +kernel

private theorem box18909_3_gram207_run : box18909_3_gram206_left.bind (run row18909Orientation.signs 26 0xb084b0626052b471b27160515031539761946453b17261526532b7a175a172a1b27163906395a195b184b7a3b4a3605250719051) = box18909_3_gram207_run0 :=
  box18909_3_gram207_run0_eq

def box18909_3_gram207 : Tree 12 := .close 26 0xb084b0626052b471b27160515031539761946453b17261526532b7a175a172a1b27163906395a195b184b7a3b4a3605250719051
private theorem box18909_3_gram207_checked : box18909_3_gram207.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram206_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram207_run (by decide +kernel)

private def box18909_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram206_right.bind (run row18909Orientation.signs 32 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b07390739253b472b172b7a175a170a1b271427190515031213032105397429672a5a195b184b7a3b4a375937293a9739253a05275a1a491a271a9512130a3103210))).map Grid.toRows)
private def box18909_3_gram208_run0 : Option (Grid 12) := box18909_3_gram208_run0Rows.map Grid.ofRows
private theorem box18909_3_gram208_run0_eq : (box18909_3_gram206_right.bind (run row18909Orientation.signs 32 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b07390739253b472b172b7a175a170a1b271427190515031213032105397429672a5a195b184b7a3b4a375937293a9739253a05275a1a491a271a9512130a3103210)) = box18909_3_gram208_run0 := by decide +kernel

private def box18909_3_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram208_run0.bind (run row18909Orientation.signs 14 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b073))).map Grid.toRows)
private def box18909_3_gram208_run32 : Option (Grid 12) := box18909_3_gram208_run32Rows.map Grid.ofRows
private theorem box18909_3_gram208_run32_eq : (box18909_3_gram208_run0.bind (run row18909Orientation.signs 14 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b073)) = box18909_3_gram208_run32 := by decide +kernel

private theorem box18909_3_gram208_run : box18909_3_gram206_right.bind (run row18909Orientation.signs 46 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b07390739253b472b172b7a175a170a1b271427190515031213032105397429672a5a195b184b7a3b4a375937293a9739253a05275a1a491a271a9512130a3103210) = box18909_3_gram208_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b07390739253b472b172b7a175a170a1b271427190515031213032105397429672a5a195b184b7a3b4a375937293a9739253a05275a1a491a271a9512130a3103210 box18909_3_gram208_run0_eq (box18909_3_gram208_run32_eq)

def box18909_3_gram208 : Tree 12 := .close 46 0xb072b06272b1b7a1b271b721217072a5b184b084759372937093b07390739253b472b172b7a175a170a1b271427190515031213032105397429672a5a195b184b7a3b4a375937293a9739253a05275a1a491a271a9512130a3103210
private theorem box18909_3_gram208_checked : box18909_3_gram208.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram206_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram208_run (by decide +kernel)

def box18909_3_gram206 : Tree 12 := .split 143 0xb3a8a1957293a97392532153a052a271a071a8402130a3103210539772a5a1957293a97392532153a05275a1a491a271a071a480a8402130a310321072a5a19575937293a973925321532130a31032105397a195a9732153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a2712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a071a310539772a5a195a973a05275a1a271a071a31072a5a195a973a352a052a271a07172a5a195a2937293925375a1a971729021303210a395a1957593b193819370932153a9719031 5 9 (145590208399609) box18909_3_gram207 box18909_3_gram208
private theorem box18909_3_gram206_checked : box18909_3_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram204_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram206_run box18909_3_gram206_left_eq box18909_3_gram206_right_eq box18909_3_gram207_checked box18909_3_gram208_checked

def box18909_3_gram204 : Tree 12 := .split 41 0xa195a971a195759174914391a971435190514031a1959174a093749154914391a971a471a097a195917470937491a9714351905153419031a1959174749154914391a971a397a1958194719491747491a971 3 9 (-87492275760244) box18909_3_gram205 box18909_3_gram206
private theorem box18909_3_gram204_checked : box18909_3_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram198_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram204_run box18909_3_gram204_left_eq box18909_3_gram204_right_eq box18909_3_gram205_checked box18909_3_gram206_checked

def box18909_3_gram198 : Tree 12 := .split 3 0x639570939051 1 9 (109769308644660) box18909_3_gram199 box18909_3_gram204
private theorem box18909_3_gram198_checked : box18909_3_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram197_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram198_run box18909_3_gram198_left_eq box18909_3_gram198_right_eq box18909_3_gram199_checked box18909_3_gram204_checked

private def box18909_3_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram197_right.bind (run row18909Orientation.signs 7 0xa1956592a9514296a1959253a951))).map Grid.toRows)
private def box18909_3_gram209_run0 : Option (Grid 12) := box18909_3_gram209_run0Rows.map Grid.ofRows
private theorem box18909_3_gram209_run0_eq : (box18909_3_gram197_right.bind (run row18909Orientation.signs 7 0xa1956592a9514296a1959253a951)) = box18909_3_gram209_run0 := by decide +kernel

private theorem box18909_3_gram209_run : box18909_3_gram197_right.bind (run row18909Orientation.signs 7 0xa1956592a9514296a1959253a951) = box18909_3_gram209_run0 :=
  box18909_3_gram209_run0_eq

private def box18909_3_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram209_run0 0 0 1 9 (109769308644660) false).map Grid.toRows)
private def box18909_3_gram209_left : Option (Grid 12) := box18909_3_gram209_leftRows.map Grid.ofRows
private theorem box18909_3_gram209_left_eq : splitChild? row18909Orientation.signs box18909_3_gram209_run0 0 0 1 9 (109769308644660) false = box18909_3_gram209_left := by decide +kernel

private def box18909_3_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram209_run0 0 0 1 9 (109769308644660) true).map Grid.toRows)
private def box18909_3_gram209_right : Option (Grid 12) := box18909_3_gram209_rightRows.map Grid.ofRows
private theorem box18909_3_gram209_right_eq : splitChild? row18909Orientation.signs box18909_3_gram209_run0 0 0 1 9 (109769308644660) true = box18909_3_gram209_right := by decide +kernel

private def box18909_3_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram209_left.bind (run row18909Orientation.signs 10 0x32a5a293a352a291a9713210a397a1952195a951))).map Grid.toRows)
private def box18909_3_gram210_run0 : Option (Grid 12) := box18909_3_gram210_run0Rows.map Grid.ofRows
private theorem box18909_3_gram210_run0_eq : (box18909_3_gram209_left.bind (run row18909Orientation.signs 10 0x32a5a293a352a291a9713210a397a1952195a951)) = box18909_3_gram210_run0 := by decide +kernel

private theorem box18909_3_gram210_run : box18909_3_gram209_left.bind (run row18909Orientation.signs 10 0x32a5a293a352a291a9713210a397a1952195a951) = box18909_3_gram210_run0 :=
  box18909_3_gram210_run0_eq

def box18909_3_gram210 : Tree 12 := .close 10 0x32a5a293a352a291a9713210a397a1952195a951
private theorem box18909_3_gram210_checked : box18909_3_gram210.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram209_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram210_run (by decide +kernel)

private def box18909_3_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram209_right.bind (run row18909Orientation.signs 32 0x21535362632153212130321032a56395619421949174a29392537491a971645121303210a3974296a1956194219491749253649261529532749154914291a971a95121303210a1957194219491744253749154914391a951))).map Grid.toRows)
private def box18909_3_gram211_run0 : Option (Grid 12) := box18909_3_gram211_run0Rows.map Grid.ofRows
private theorem box18909_3_gram211_run0_eq : (box18909_3_gram209_right.bind (run row18909Orientation.signs 32 0x21535362632153212130321032a56395619421949174a29392537491a971645121303210a3974296a1956194219491749253649261529532749154914291a971a95121303210a1957194219491744253749154914391a951)) = box18909_3_gram211_run0 := by decide +kernel

private def box18909_3_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram211_run0.bind (run row18909Orientation.signs 12 0x21535362632153212130321032a56395619421949174a293))).map Grid.toRows)
private def box18909_3_gram211_run32 : Option (Grid 12) := box18909_3_gram211_run32Rows.map Grid.ofRows
private theorem box18909_3_gram211_run32_eq : (box18909_3_gram211_run0.bind (run row18909Orientation.signs 12 0x21535362632153212130321032a56395619421949174a293)) = box18909_3_gram211_run32 := by decide +kernel

private theorem box18909_3_gram211_run : box18909_3_gram209_right.bind (run row18909Orientation.signs 44 0x21535362632153212130321032a56395619421949174a29392537491a971645121303210a3974296a1956194219491749253649261529532749154914291a971a95121303210a1957194219491744253749154914391a951) = box18909_3_gram211_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x21535362632153212130321032a56395619421949174a29392537491a971645121303210a3974296a1956194219491749253649261529532749154914291a971a95121303210a1957194219491744253749154914391a951 box18909_3_gram211_run0_eq (box18909_3_gram211_run32_eq)

def box18909_3_gram211 : Tree 12 := .close 44 0x21535362632153212130321032a56395619421949174a29392537491a971645121303210a3974296a1956194219491749253649261529532749154914291a971a95121303210a1957194219491744253749154914391a951
private theorem box18909_3_gram211_checked : box18909_3_gram211.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram209_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram211_run (by decide +kernel)

def box18909_3_gram209 : Tree 12 := .split 7 0xa1956592a9514296a1959253a951 1 9 (109769308644660) box18909_3_gram210 box18909_3_gram211
private theorem box18909_3_gram209_checked : box18909_3_gram209.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram197_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram209_run box18909_3_gram209_left_eq box18909_3_gram209_right_eq box18909_3_gram210_checked box18909_3_gram211_checked

def box18909_3_gram197 : Tree 12 := .split 10 0x9174749191747491917465927491917492539532 5 9 (163324995759257) box18909_3_gram198 box18909_3_gram209
theorem box18909_3_gram197_checked : box18909_3_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram196_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram197_run box18909_3_gram197_left_eq box18909_3_gram197_right_eq box18909_3_gram198_checked box18909_3_gram209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
