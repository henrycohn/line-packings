module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram196_left.bind (run row27658Orientation.signs 20 0xb1939174974090539540b0839053534140319540b384b18490538471547153714371807150717310))).map Grid.toRows)
private def box27658_14_gram197_run0 : Option (Grid 12) := box27658_14_gram197_run0Rows.map Grid.ofRows
private theorem box27658_14_gram197_run0_eq : (box27658_14_gram196_left.bind (run row27658Orientation.signs 20 0xb1939174974090539540b0839053534140319540b384b18490538471547153714371807150717310)) = box27658_14_gram197_run0 := by decide +kernel

private theorem box27658_14_gram197_run : box27658_14_gram196_left.bind (run row27658Orientation.signs 20 0xb1939174974090539540b0839053534140319540b384b18490538471547153714371807150717310) = box27658_14_gram197_run0 :=
  box27658_14_gram197_run0_eq

private def box27658_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram197_run0 0 0 0 7 (118894653613086) false).map Grid.toRows)
private def box27658_14_gram197_left : Option (Grid 12) := box27658_14_gram197_leftRows.map Grid.ofRows
private theorem box27658_14_gram197_left_eq : splitChild? row27658Orientation.signs box27658_14_gram197_run0 0 0 0 7 (118894653613086) false = box27658_14_gram197_left := by decide +kernel

private def box27658_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram197_run0 0 0 0 7 (118894653613086) true).map Grid.toRows)
private def box27658_14_gram197_right : Option (Grid 12) := box27658_14_gram197_rightRows.map Grid.ofRows
private theorem box27658_14_gram197_right_eq : splitChild? row27658Orientation.signs box27658_14_gram197_run0 0 0 0 7 (118894653613086) true = box27658_14_gram197_right := by decide +kernel

private def box27658_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram197_left.bind (run row27658Orientation.signs 12 0xb7819540b19340319174b283437182703270b74097407310))).map Grid.toRows)
private def box27658_14_gram198_run0 : Option (Grid 12) := box27658_14_gram198_run0Rows.map Grid.ofRows
private theorem box27658_14_gram198_run0_eq : (box27658_14_gram197_left.bind (run row27658Orientation.signs 12 0xb7819540b19340319174b283437182703270b74097407310)) = box27658_14_gram198_run0 := by decide +kernel

private theorem box27658_14_gram198_run : box27658_14_gram197_left.bind (run row27658Orientation.signs 12 0xb7819540b19340319174b283437182703270b74097407310) = box27658_14_gram198_run0 :=
  box27658_14_gram198_run0_eq

private def box27658_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram198_run0 0 0 1 7 (-83500786553762) false).map Grid.toRows)
private def box27658_14_gram198_left : Option (Grid 12) := box27658_14_gram198_leftRows.map Grid.ofRows
private theorem box27658_14_gram198_left_eq : splitChild? row27658Orientation.signs box27658_14_gram198_run0 0 0 1 7 (-83500786553762) false = box27658_14_gram198_left := by decide +kernel

private def box27658_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram198_run0 0 0 1 7 (-83500786553762) true).map Grid.toRows)
private def box27658_14_gram198_right : Option (Grid 12) := box27658_14_gram198_rightRows.map Grid.ofRows
private theorem box27658_14_gram198_right_eq : splitChild? row27658Orientation.signs box27658_14_gram198_run0 0 0 1 7 (-83500786553762) true = box27658_14_gram198_right := by decide +kernel

private def box27658_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram198_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270954065bab384b593b673217380735073905376328471547153714371827150714071327021707310))).map Grid.toRows)
private def box27658_14_gram199_run0 : Option (Grid 12) := box27658_14_gram199_run0Rows.map Grid.ofRows
private theorem box27658_14_gram199_run0_eq : (box27658_14_gram198_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270954065bab384b593b673217380735073905376328471547153714371827150714071327021707310)) = box27658_14_gram199_run0 := by decide +kernel

private def box27658_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram199_run0.bind (run row27658Orientation.signs 11 0xb2a5a265b284b593659395636352b4904270954065ba))).map Grid.toRows)
private def box27658_14_gram199_run32 : Option (Grid 12) := box27658_14_gram199_run32Rows.map Grid.ofRows
private theorem box27658_14_gram199_run32_eq : (box27658_14_gram199_run0.bind (run row27658Orientation.signs 11 0xb2a5a265b284b593659395636352b4904270954065ba)) = box27658_14_gram199_run32 := by decide +kernel

private theorem box27658_14_gram199_run : box27658_14_gram198_left.bind (run row27658Orientation.signs 43 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270954065bab384b593b673217380735073905376328471547153714371827150714071327021707310) = box27658_14_gram199_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270954065bab384b593b673217380735073905376328471547153714371827150714071327021707310 box27658_14_gram199_run0_eq (box27658_14_gram199_run32_eq)

def box27658_14_gram199 : Tree 12 := .close 43 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270954065bab384b593b673217380735073905376328471547153714371827150714071327021707310
private theorem box27658_14_gram199_checked : box27658_14_gram199.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram199_run (by decide +kernel)

private def box27658_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram198_right.bind (run row27658Orientation.signs 23 0x65bab695b593954090539540a395905365325031954052739053b781534140319540b384b1848471547143715071))).map Grid.toRows)
private def box27658_14_gram200_run0 : Option (Grid 12) := box27658_14_gram200_run0Rows.map Grid.ofRows
private theorem box27658_14_gram200_run0_eq : (box27658_14_gram198_right.bind (run row27658Orientation.signs 23 0x65bab695b593954090539540a395905365325031954052739053b781534140319540b384b1848471547143715071)) = box27658_14_gram200_run0 := by decide +kernel

private theorem box27658_14_gram200_run : box27658_14_gram198_right.bind (run row27658Orientation.signs 23 0x65bab695b593954090539540a395905365325031954052739053b781534140319540b384b1848471547143715071) = box27658_14_gram200_run0 :=
  box27658_14_gram200_run0_eq

private def box27658_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram200_run0 0 0 0 7 (116392744772820) false).map Grid.toRows)
private def box27658_14_gram200_left : Option (Grid 12) := box27658_14_gram200_leftRows.map Grid.ofRows
private theorem box27658_14_gram200_left_eq : splitChild? row27658Orientation.signs box27658_14_gram200_run0 0 0 0 7 (116392744772820) false = box27658_14_gram200_left := by decide +kernel

private def box27658_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram200_run0 0 0 0 7 (116392744772820) true).map Grid.toRows)
private def box27658_14_gram200_right : Option (Grid 12) := box27658_14_gram200_rightRows.map Grid.ofRows
private theorem box27658_14_gram200_right_eq : splitChild? row27658Orientation.signs box27658_14_gram200_run0 0 0 0 7 (116392744772820) true = box27658_14_gram200_right := by decide +kernel

private def box27658_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram200_left.bind (run row27658Orientation.signs 23 0x954065bab695b59390536532954065bab6952174b59352739053534150414270b384437140714231327021707310))).map Grid.toRows)
private def box27658_14_gram201_run0 : Option (Grid 12) := box27658_14_gram201_run0Rows.map Grid.ofRows
private theorem box27658_14_gram201_run0_eq : (box27658_14_gram200_left.bind (run row27658Orientation.signs 23 0x954065bab695b59390536532954065bab6952174b59352739053534150414270b384437140714231327021707310)) = box27658_14_gram201_run0 := by decide +kernel

private theorem box27658_14_gram201_run : box27658_14_gram200_left.bind (run row27658Orientation.signs 23 0x954065bab695b59390536532954065bab6952174b59352739053534150414270b384437140714231327021707310) = box27658_14_gram201_run0 :=
  box27658_14_gram201_run0_eq

private def box27658_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram201_run0 0 0 1 7 (-81549718562356) false).map Grid.toRows)
private def box27658_14_gram201_left : Option (Grid 12) := box27658_14_gram201_leftRows.map Grid.ofRows
private theorem box27658_14_gram201_left_eq : splitChild? row27658Orientation.signs box27658_14_gram201_run0 0 0 1 7 (-81549718562356) false = box27658_14_gram201_left := by decide +kernel

private def box27658_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram201_run0 0 0 1 7 (-81549718562356) true).map Grid.toRows)
private def box27658_14_gram201_right : Option (Grid 12) := box27658_14_gram201_rightRows.map Grid.ofRows
private theorem box27658_14_gram201_right_eq : splitChild? row27658Orientation.signs box27658_14_gram201_run0 0 0 1 7 (-81549718562356) true = box27658_14_gram201_right := by decide +kernel

private def box27658_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram201_left.bind (run row27658Orientation.signs 32 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b6956095617592652174b593b193b083657352739173925390536132b781534142709740954065bab695b384b184507465735273905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_14_gram202_run0 : Option (Grid 12) := box27658_14_gram202_run0Rows.map Grid.ofRows
private theorem box27658_14_gram202_run0_eq : (box27658_14_gram201_left.bind (run row27658Orientation.signs 32 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b6956095617592652174b593b193b083657352739173925390536132b781534142709740954065bab695b384b184507465735273905376328471547143715071407132707310)) = box27658_14_gram202_run0 := by decide +kernel

private def box27658_14_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram202_run0.bind (run row27658Orientation.signs 18 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b69560956175))).map Grid.toRows)
private def box27658_14_gram202_run32 : Option (Grid 12) := box27658_14_gram202_run32Rows.map Grid.ofRows
private theorem box27658_14_gram202_run32_eq : (box27658_14_gram202_run0.bind (run row27658Orientation.signs 18 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b69560956175)) = box27658_14_gram202_run32 := by decide +kernel

private theorem box27658_14_gram202_run : box27658_14_gram201_left.bind (run row27658Orientation.signs 50 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b6956095617592652174b593b193b083657352739173925390536132b781534142709740954065bab695b384b184507465735273905376328471547143715071407132707310) = box27658_14_gram202_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b6956095617592652174b593b193b083657352739173925390536132b781534142709740954065bab695b384b184507465735273905376328471547143715071407132707310 box27658_14_gram202_run0_eq (box27658_14_gram202_run32_eq)

def box27658_14_gram202 : Tree 12 := .close 50 0xb062b652b0526052b5326532b28182715271217065bab5a6b296b176b6a5b6956095617592652174b593b193b083657352739173925390536132b781534142709740954065bab695b384b184507465735273905376328471547143715071407132707310
private theorem box27658_14_gram202_checked : box27658_14_gram202.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram201_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram202_run (by decide +kernel)

private def box27658_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram201_right.bind (run row27658Orientation.signs 17 0x21b8b176b6a5b2a5a265b5938173615276326532b781537182715271327021707310))).map Grid.toRows)
private def box27658_14_gram203_run0 : Option (Grid 12) := box27658_14_gram203_run0Rows.map Grid.ofRows
private theorem box27658_14_gram203_run0_eq : (box27658_14_gram201_right.bind (run row27658Orientation.signs 17 0x21b8b176b6a5b2a5a265b5938173615276326532b781537182715271327021707310)) = box27658_14_gram203_run0 := by decide +kernel

private theorem box27658_14_gram203_run : box27658_14_gram201_right.bind (run row27658Orientation.signs 17 0x21b8b176b6a5b2a5a265b5938173615276326532b781537182715271327021707310) = box27658_14_gram203_run0 :=
  box27658_14_gram203_run0_eq

def box27658_14_gram203 : Tree 12 := .close 17 0x21b8b176b6a5b2a5a265b5938173615276326532b781537182715271327021707310
private theorem box27658_14_gram203_checked : box27658_14_gram203.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram201_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram203_run (by decide +kernel)

def box27658_14_gram201 : Tree 12 := .split 23 0x954065bab695b59390536532954065bab6952174b59352739053534150414270b384437140714231327021707310 1 7 (-81549718562356) box27658_14_gram202 box27658_14_gram203
private theorem box27658_14_gram201_checked : box27658_14_gram201.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram200_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram201_run box27658_14_gram201_left_eq box27658_14_gram201_right_eq box27658_14_gram202_checked box27658_14_gram203_checked

private def box27658_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram200_right.bind (run row27658Orientation.signs 32 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265a1659174b59398736573527390535341504142314031987082709740954065bab695b384867365736173217380739053a1527632437150714071327021707310))).map Grid.toRows)
private def box27658_14_gram204_run0 : Option (Grid 12) := box27658_14_gram204_run0Rows.map Grid.ofRows
private theorem box27658_14_gram204_run0_eq : (box27658_14_gram200_right.bind (run row27658Orientation.signs 32 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265a1659174b59398736573527390535341504142314031987082709740954065bab695b384867365736173217380739053a1527632437150714071327021707310)) = box27658_14_gram204_run0 := by decide +kernel

private def box27658_14_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram204_run0.bind (run row27658Orientation.signs 32 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265))).map Grid.toRows)
private def box27658_14_gram204_run32 : Option (Grid 12) := box27658_14_gram204_run32Rows.map Grid.ofRows
private theorem box27658_14_gram204_run32_eq : (box27658_14_gram204_run0.bind (run row27658Orientation.signs 32 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265)) = box27658_14_gram204_run32 := by decide +kernel

private def box27658_14_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram204_run32.bind (run row27658Orientation.signs 8 0xb562b5326532b681b2818671b2618261))).map Grid.toRows)
private def box27658_14_gram204_run64 : Option (Grid 12) := box27658_14_gram204_run64Rows.map Grid.ofRows
private theorem box27658_14_gram204_run64_eq : (box27658_14_gram204_run32.bind (run row27658Orientation.signs 8 0xb562b5326532b681b2818671b2618261)) = box27658_14_gram204_run64 := by decide +kernel

private theorem box27658_14_gram204_run : box27658_14_gram200_right.bind (run row27658Orientation.signs 72 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265a1659174b59398736573527390535341504142314031987082709740954065bab695b384867365736173217380739053a1527632437150714071327021707310) = box27658_14_gram204_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265a1659174b59398736573527390535341504142314031987082709740954065bab695b384867365736173217380739053a1527632437150714071327021707310 box27658_14_gram204_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265 box27658_14_gram204_run32_eq (box27658_14_gram204_run64_eq))

def box27658_14_gram204 : Tree 12 := .close 72 0xb562b5326532b681b2818671b261826165ba86b963b961b8b5a6b3a6b176b6a563956175a3652174b593b193b6837653a352635265328671a321987042709740954065ba86b9b5a6b6a5b6956175a265a1659174b59398736573527390535341504142314031987082709740954065bab695b384867365736173217380739053a1527632437150714071327021707310
private theorem box27658_14_gram204_checked : box27658_14_gram204.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram200_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram204_run (by decide +kernel)

def box27658_14_gram200 : Tree 12 := .split 23 0x65bab695b593954090539540a395905365325031954052739053b781534140319540b384b1848471547143715071 0 7 (116392744772820) box27658_14_gram201 box27658_14_gram204
private theorem box27658_14_gram200_checked : box27658_14_gram200.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram198_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram200_run box27658_14_gram200_left_eq box27658_14_gram200_right_eq box27658_14_gram201_checked box27658_14_gram204_checked

def box27658_14_gram198 : Tree 12 := .split 12 0xb7819540b19340319174b283437182703270b74097407310 1 7 (-83500786553762) box27658_14_gram199 box27658_14_gram200
private theorem box27658_14_gram198_checked : box27658_14_gram198.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram197_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram198_run box27658_14_gram198_left_eq box27658_14_gram198_right_eq box27658_14_gram199_checked box27658_14_gram200_checked

private def box27658_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram197_right.bind (run row27658Orientation.signs 32 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740954065bab084b593b083b673657352739053b281534150414231403182709540b384b28321738073607390537632b781437150714071827032702170b7407310))).map Grid.toRows)
private def box27658_14_gram205_run0 : Option (Grid 12) := box27658_14_gram205_run0Rows.map Grid.ofRows
private theorem box27658_14_gram205_run0_eq : (box27658_14_gram197_right.bind (run row27658Orientation.signs 32 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740954065bab084b593b083b673657352739053b281534150414231403182709540b384b28321738073607390537632b781437150714071827032702170b7407310)) = box27658_14_gram205_run0 := by decide +kernel

private def box27658_14_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram205_run0.bind (run row27658Orientation.signs 32 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740))).map Grid.toRows)
private def box27658_14_gram205_run32 : Option (Grid 12) := box27658_14_gram205_run32Rows.map Grid.ofRows
private theorem box27658_14_gram205_run32_eq : (box27658_14_gram205_run0.bind (run row27658Orientation.signs 32 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740)) = box27658_14_gram205_run32 := by decide +kernel

private def box27658_14_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram205_run32.bind (run row27658Orientation.signs 18 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052))).map Grid.toRows)
private def box27658_14_gram205_run64 : Option (Grid 12) := box27658_14_gram205_run64Rows.map Grid.ofRows
private theorem box27658_14_gram205_run64_eq : (box27658_14_gram205_run32.bind (run row27658Orientation.signs 18 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052)) = box27658_14_gram205_run64 := by decide +kernel

private theorem box27658_14_gram205_run : box27658_14_gram197_right.bind (run row27658Orientation.signs 82 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740954065bab084b593b083b673657352739053b281534150414231403182709540b384b28321738073607390537632b781437150714071827032702170b7407310) = box27658_14_gram205_run64 :=
  run_from_eq row27658Orientation.signs 32 50 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740954065bab084b593b083b673657352739053b281534150414231403182709540b384b28321738073607390537632b781437150714071827032702170b7407310 box27658_14_gram205_run0_eq (run_from_eq row27658Orientation.signs 32 18 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740 box27658_14_gram205_run32_eq (box27658_14_gram205_run64_eq))

def box27658_14_gram205 : Tree 12 := .close 82 0xa07676a560a5a765a065a0b4b0a465a3b083a763a7536053a3b2b352a3526352a0526052b490a45065baa3b9a0b9b5a6a296b6a5b2a5b0a5a265b284b59392539053a952a052b490b670954065bab5a6b6a5b695a265b59392539053605250314270b740954065bab084b593b083b673657352739053b281534150414231403182709540b384b28321738073607390537632b781437150714071827032702170b7407310
private theorem box27658_14_gram205_checked : box27658_14_gram205.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram197_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram205_run (by decide +kernel)

def box27658_14_gram197 : Tree 12 := .split 20 0xb1939174974090539540b0839053534140319540b384b18490538471547153714371807150717310 0 7 (118894653613086) box27658_14_gram198 box27658_14_gram205
theorem box27658_14_gram197_checked : box27658_14_gram197.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram196_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram197_run box27658_14_gram197_left_eq box27658_14_gram197_right_eq box27658_14_gram198_checked box27658_14_gram205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
