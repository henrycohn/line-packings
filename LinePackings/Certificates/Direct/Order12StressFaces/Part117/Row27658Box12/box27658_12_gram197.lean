module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram175_right.bind (run row27658Orientation.signs 7 0x4350b08486728071507182707310))).map Grid.toRows)
private def box27658_12_gram197_run0 : Option (Grid 12) := box27658_12_gram197_run0Rows.map Grid.ofRows
private theorem box27658_12_gram197_run0_eq : (box27658_12_gram175_right.bind (run row27658Orientation.signs 7 0x4350b08486728071507182707310)) = box27658_12_gram197_run0 := by decide +kernel

private theorem box27658_12_gram197_run : box27658_12_gram175_right.bind (run row27658Orientation.signs 7 0x4350b08486728071507182707310) = box27658_12_gram197_run0 :=
  box27658_12_gram197_run0_eq

private def box27658_12_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram197_run0 0 0 1 7 (-79486479732840) false).map Grid.toRows)
private def box27658_12_gram197_left : Option (Grid 12) := box27658_12_gram197_leftRows.map Grid.ofRows
private theorem box27658_12_gram197_left_eq : splitChild? row27658Orientation.signs box27658_12_gram197_run0 0 0 1 7 (-79486479732840) false = box27658_12_gram197_left := by decide +kernel

private def box27658_12_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram197_run0 0 0 1 7 (-79486479732840) true).map Grid.toRows)
private def box27658_12_gram197_right : Option (Grid 12) := box27658_12_gram197_rightRows.map Grid.ofRows
private theorem box27658_12_gram197_right_eq : splitChild? row27658Orientation.signs box27658_12_gram197_run0 0 0 1 7 (-79486479732840) true = box27658_12_gram197_right := by decide +kernel

private def box27658_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram197_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_12_gram198_run0 : Option (Grid 12) := box27658_12_gram198_run0Rows.map Grid.ofRows
private theorem box27658_12_gram198_run0_eq : (box27658_12_gram197_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_12_gram198_run0 := by decide +kernel

private theorem box27658_12_gram198_run : box27658_12_gram197_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_12_gram198_run0 :=
  box27658_12_gram198_run0_eq

def box27658_12_gram198 : Tree 12 := .close 1 0x7210
private theorem box27658_12_gram198_checked : box27658_12_gram198.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram197_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram198_run (by decide +kernel)

private def box27658_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram197_right.bind (run row27658Orientation.signs 19 0xb781b193914091749053b590b74097409540b08397539053534140319540b384547143715071))).map Grid.toRows)
private def box27658_12_gram199_run0 : Option (Grid 12) := box27658_12_gram199_run0Rows.map Grid.ofRows
private theorem box27658_12_gram199_run0_eq : (box27658_12_gram197_right.bind (run row27658Orientation.signs 19 0xb781b193914091749053b590b74097409540b08397539053534140319540b384547143715071)) = box27658_12_gram199_run0 := by decide +kernel

private theorem box27658_12_gram199_run : box27658_12_gram197_right.bind (run row27658Orientation.signs 19 0xb781b193914091749053b590b74097409540b08397539053534140319540b384547143715071) = box27658_12_gram199_run0 :=
  box27658_12_gram199_run0_eq

private def box27658_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram199_run0 0 0 0 7 (129838714752568) false).map Grid.toRows)
private def box27658_12_gram199_left : Option (Grid 12) := box27658_12_gram199_leftRows.map Grid.ofRows
private theorem box27658_12_gram199_left_eq : splitChild? row27658Orientation.signs box27658_12_gram199_run0 0 0 0 7 (129838714752568) false = box27658_12_gram199_left := by decide +kernel

private def box27658_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram199_run0 0 0 0 7 (129838714752568) true).map Grid.toRows)
private def box27658_12_gram199_right : Option (Grid 12) := box27658_12_gram199_rightRows.map Grid.ofRows
private theorem box27658_12_gram199_right_eq : splitChild? row27658Orientation.signs box27658_12_gram199_run0 0 0 0 7 (129838714752568) true = box27658_12_gram199_right := by decide +kernel

private def box27658_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram199_left.bind (run row27658Orientation.signs 7 0xb5909540b083b384437132707310))).map Grid.toRows)
private def box27658_12_gram200_run0 : Option (Grid 12) := box27658_12_gram200_run0Rows.map Grid.ofRows
private theorem box27658_12_gram200_run0_eq : (box27658_12_gram199_left.bind (run row27658Orientation.signs 7 0xb5909540b083b384437132707310)) = box27658_12_gram200_run0 := by decide +kernel

private theorem box27658_12_gram200_run : box27658_12_gram199_left.bind (run row27658Orientation.signs 7 0xb5909540b083b384437132707310) = box27658_12_gram200_run0 :=
  box27658_12_gram200_run0_eq

private def box27658_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram200_run0 0 0 1 7 (-75173840025704) false).map Grid.toRows)
private def box27658_12_gram200_left : Option (Grid 12) := box27658_12_gram200_leftRows.map Grid.ofRows
private theorem box27658_12_gram200_left_eq : splitChild? row27658Orientation.signs box27658_12_gram200_run0 0 0 1 7 (-75173840025704) false = box27658_12_gram200_left := by decide +kernel

private def box27658_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram200_run0 0 0 1 7 (-75173840025704) true).map Grid.toRows)
private def box27658_12_gram200_right : Option (Grid 12) := box27658_12_gram200_rightRows.map Grid.ofRows
private theorem box27658_12_gram200_right_eq : splitChild? row27658Orientation.signs box27658_12_gram200_run0 0 0 1 7 (-75173840025704) true = box27658_12_gram200_right := by decide +kernel

private def box27658_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram200_left.bind (run row27658Orientation.signs 32 0xb562b652b28165bab5a6b176b6a5b2a5b6956175a265b593b193657352735341b5908270954065bab296b384b084b6736173217380739253905391437632547143715071407132707310))).map Grid.toRows)
private def box27658_12_gram201_run0 : Option (Grid 12) := box27658_12_gram201_run0Rows.map Grid.ofRows
private theorem box27658_12_gram201_run0_eq : (box27658_12_gram200_left.bind (run row27658Orientation.signs 32 0xb562b652b28165bab5a6b176b6a5b2a5b6956175a265b593b193657352735341b5908270954065bab296b384b084b6736173217380739253905391437632547143715071407132707310)) = box27658_12_gram201_run0 := by decide +kernel

private def box27658_12_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram201_run0.bind (run row27658Orientation.signs 5 0xb562b652b28165bab5a6))).map Grid.toRows)
private def box27658_12_gram201_run32 : Option (Grid 12) := box27658_12_gram201_run32Rows.map Grid.ofRows
private theorem box27658_12_gram201_run32_eq : (box27658_12_gram201_run0.bind (run row27658Orientation.signs 5 0xb562b652b28165bab5a6)) = box27658_12_gram201_run32 := by decide +kernel

private theorem box27658_12_gram201_run : box27658_12_gram200_left.bind (run row27658Orientation.signs 37 0xb562b652b28165bab5a6b176b6a5b2a5b6956175a265b593b193657352735341b5908270954065bab296b384b084b6736173217380739253905391437632547143715071407132707310) = box27658_12_gram201_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb562b652b28165bab5a6b176b6a5b2a5b6956175a265b593b193657352735341b5908270954065bab296b384b084b6736173217380739253905391437632547143715071407132707310 box27658_12_gram201_run0_eq (box27658_12_gram201_run32_eq)

def box27658_12_gram201 : Tree 12 := .close 37 0xb562b652b28165bab5a6b176b6a5b2a5b6956175a265b593b193657352735341b5908270954065bab296b384b084b6736173217380739253905391437632547143715071407132707310
private theorem box27658_12_gram201_checked : box27658_12_gram201.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram200_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram201_run (by decide +kernel)

private def box27658_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram200_right.bind (run row27658Orientation.signs 20 0xb19365bab6959174b593b5909740954090536532954052739053b78153414031b384547143715071))).map Grid.toRows)
private def box27658_12_gram202_run0 : Option (Grid 12) := box27658_12_gram202_run0Rows.map Grid.ofRows
private theorem box27658_12_gram202_run0_eq : (box27658_12_gram200_right.bind (run row27658Orientation.signs 20 0xb19365bab6959174b593b5909740954090536532954052739053b78153414031b384547143715071)) = box27658_12_gram202_run0 := by decide +kernel

private theorem box27658_12_gram202_run : box27658_12_gram200_right.bind (run row27658Orientation.signs 20 0xb19365bab6959174b593b5909740954090536532954052739053b78153414031b384547143715071) = box27658_12_gram202_run0 :=
  box27658_12_gram202_run0_eq

private def box27658_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram202_run0 0 0 0 7 (127152093055882) false).map Grid.toRows)
private def box27658_12_gram202_left : Option (Grid 12) := box27658_12_gram202_leftRows.map Grid.ofRows
private theorem box27658_12_gram202_left_eq : splitChild? row27658Orientation.signs box27658_12_gram202_run0 0 0 0 7 (127152093055882) false = box27658_12_gram202_left := by decide +kernel

private def box27658_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram202_run0 0 0 0 7 (127152093055882) true).map Grid.toRows)
private def box27658_12_gram202_right : Option (Grid 12) := box27658_12_gram202_rightRows.map Grid.ofRows
private theorem box27658_12_gram202_right_eq : splitChild? row27658Orientation.signs box27658_12_gram202_run0 0 0 0 7 (127152093055882) true = box27658_12_gram202_right := by decide +kernel

private def box27658_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram202_left.bind (run row27658Orientation.signs 32 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9b5a6b296b6a561759265b5935273905365326132b67153414031862165bab6956175b38452736173217376326532437182719870927082703270217097407310))).map Grid.toRows)
private def box27658_12_gram203_run0 : Option (Grid 12) := box27658_12_gram203_run0Rows.map Grid.ofRows
private theorem box27658_12_gram203_run0_eq : (box27658_12_gram202_left.bind (run row27658Orientation.signs 32 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9b5a6b296b6a561759265b5935273905365326132b67153414031862165bab6956175b38452736173217376326532437182719870927082703270217097407310)) = box27658_12_gram203_run0 := by decide +kernel

private def box27658_12_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram203_run0.bind (run row27658Orientation.signs 20 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9))).map Grid.toRows)
private def box27658_12_gram203_run32 : Option (Grid 12) := box27658_12_gram203_run32Rows.map Grid.ofRows
private theorem box27658_12_gram203_run32_eq : (box27658_12_gram203_run0.bind (run row27658Orientation.signs 20 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9)) = box27658_12_gram203_run32 := by decide +kernel

private theorem box27658_12_gram203_run : box27658_12_gram202_left.bind (run row27658Orientation.signs 52 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9b5a6b296b6a561759265b5935273905365326132b67153414031862165bab6956175b38452736173217376326532437182719870927082703270217097407310) = box27658_12_gram203_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9b5a6b296b6a561759265b5935273905365326132b67153414031862165bab6956175b38452736173217376326532437182719870927082703270217097407310 box27658_12_gram203_run0_eq (box27658_12_gram203_run32_eq)

def box27658_12_gram203 : Tree 12 := .close 52 0x21b8b18781b6b796b296b176b6a57695617597659265b593b683b352635265328671954065ba86b9b5a6b296b6a561759265b5935273905365326132b67153414031862165bab6956175b38452736173217376326532437182719870927082703270217097407310
private theorem box27658_12_gram203_checked : box27658_12_gram203.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram202_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram203_run (by decide +kernel)

private def box27658_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram202_right.bind (run row27658Orientation.signs 32 0x716565a3a3b2b372a3526352b781b281a321827065baa3b9a397a9b6b296b376b176b6a5b6956175a2659265a165657352736173217380739253a1527632327021707310))).map Grid.toRows)
private def box27658_12_gram204_run0 : Option (Grid 12) := box27658_12_gram204_run0Rows.map Grid.ofRows
private theorem box27658_12_gram204_run0_eq : (box27658_12_gram202_right.bind (run row27658Orientation.signs 32 0x716565a3a3b2b372a3526352b781b281a321827065baa3b9a397a9b6b296b376b176b6a5b6956175a2659265a165657352736173217380739253a1527632327021707310)) = box27658_12_gram204_run0 := by decide +kernel

private def box27658_12_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram204_run0.bind (run row27658Orientation.signs 2 0x716565a3))).map Grid.toRows)
private def box27658_12_gram204_run32 : Option (Grid 12) := box27658_12_gram204_run32Rows.map Grid.ofRows
private theorem box27658_12_gram204_run32_eq : (box27658_12_gram204_run0.bind (run row27658Orientation.signs 2 0x716565a3)) = box27658_12_gram204_run32 := by decide +kernel

private theorem box27658_12_gram204_run : box27658_12_gram202_right.bind (run row27658Orientation.signs 34 0x716565a3a3b2b372a3526352b781b281a321827065baa3b9a397a9b6b296b376b176b6a5b6956175a2659265a165657352736173217380739253a1527632327021707310) = box27658_12_gram204_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x716565a3a3b2b372a3526352b781b281a321827065baa3b9a397a9b6b296b376b176b6a5b6956175a2659265a165657352736173217380739253a1527632327021707310 box27658_12_gram204_run0_eq (box27658_12_gram204_run32_eq)

def box27658_12_gram204 : Tree 12 := .close 34 0x716565a3a3b2b372a3526352b781b281a321827065baa3b9a397a9b6b296b376b176b6a5b6956175a2659265a165657352736173217380739253a1527632327021707310
private theorem box27658_12_gram204_checked : box27658_12_gram204.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram202_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram204_run (by decide +kernel)

def box27658_12_gram202 : Tree 12 := .split 20 0xb19365bab6959174b593b5909740954090536532954052739053b78153414031b384547143715071 0 7 (127152093055882) box27658_12_gram203 box27658_12_gram204
private theorem box27658_12_gram202_checked : box27658_12_gram202.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram200_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram202_run box27658_12_gram202_left_eq box27658_12_gram202_right_eq box27658_12_gram203_checked box27658_12_gram204_checked

def box27658_12_gram200 : Tree 12 := .split 7 0xb5909540b083b384437132707310 1 7 (-75173840025704) box27658_12_gram201 box27658_12_gram202
private theorem box27658_12_gram200_checked : box27658_12_gram200.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram200_run box27658_12_gram200_left_eq box27658_12_gram200_right_eq box27658_12_gram201_checked box27658_12_gram202_checked

private def box27658_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram199_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2656532b7815341b59082709540813065bab296b184b084b193b673827352738173617321738073925390539143763243715071407132707310))).map Grid.toRows)
private def box27658_12_gram205_run0 : Option (Grid 12) := box27658_12_gram205_run0Rows.map Grid.ofRows
private theorem box27658_12_gram205_run0_eq : (box27658_12_gram199_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2656532b7815341b59082709540813065bab296b184b084b193b673827352738173617321738073925390539143763243715071407132707310)) = box27658_12_gram205_run0 := by decide +kernel

private def box27658_12_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram205_run0.bind (run row27658Orientation.signs 2 0x21b8b176))).map Grid.toRows)
private def box27658_12_gram205_run32 : Option (Grid 12) := box27658_12_gram205_run32Rows.map Grid.ofRows
private theorem box27658_12_gram205_run32_eq : (box27658_12_gram205_run0.bind (run row27658Orientation.signs 2 0x21b8b176)) = box27658_12_gram205_run32 := by decide +kernel

private theorem box27658_12_gram205_run : box27658_12_gram199_right.bind (run row27658Orientation.signs 34 0x21b8b176b6a5b2a56175a2656532b7815341b59082709540813065bab296b184b084b193b673827352738173617321738073925390539143763243715071407132707310) = box27658_12_gram205_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x21b8b176b6a5b2a56175a2656532b7815341b59082709540813065bab296b184b084b193b673827352738173617321738073925390539143763243715071407132707310 box27658_12_gram205_run0_eq (box27658_12_gram205_run32_eq)

def box27658_12_gram205 : Tree 12 := .close 34 0x21b8b176b6a5b2a56175a2656532b7815341b59082709540813065bab296b184b084b193b673827352738173617321738073925390539143763243715071407132707310
private theorem box27658_12_gram205_checked : box27658_12_gram205.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram205_run (by decide +kernel)

def box27658_12_gram199 : Tree 12 := .split 19 0xb781b193914091749053b590b74097409540b08397539053534140319540b384547143715071 0 7 (129838714752568) box27658_12_gram200 box27658_12_gram205
private theorem box27658_12_gram199_checked : box27658_12_gram199.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram197_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram199_run box27658_12_gram199_left_eq box27658_12_gram199_right_eq box27658_12_gram200_checked box27658_12_gram205_checked

def box27658_12_gram197 : Tree 12 := .split 7 0x4350b08486728071507182707310 1 7 (-79486479732840) box27658_12_gram198 box27658_12_gram199
theorem box27658_12_gram197_checked : box27658_12_gram197.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram175_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram197_run box27658_12_gram197_left_eq box27658_12_gram197_right_eq box27658_12_gram198_checked box27658_12_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
