module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12.Bounds

/-! # Gram checks for row 30129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_12_gram90_run : box30129_12_gram74_right.bind (run row30129Orientation.signs 0 0x0) = box30129_12_gram74_right :=
  run_from_zero row30129Orientation.signs 0 box30129_12_gram74_right

private def box30129_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram74_right 0 0 4 5 (73909542334549) false).map Grid.toRows)
private def box30129_12_gram90_left : Option (Grid 12) := box30129_12_gram90_leftRows.map Grid.ofRows
private theorem box30129_12_gram90_left_eq : splitChild? row30129Orientation.signs box30129_12_gram74_right 0 0 4 5 (73909542334549) false = box30129_12_gram90_left := by decide +kernel

private def box30129_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram74_right 0 0 4 5 (73909542334549) true).map Grid.toRows)
private def box30129_12_gram90_right : Option (Grid 12) := box30129_12_gram90_rightRows.map Grid.ofRows
private theorem box30129_12_gram90_right_eq : splitChild? row30129Orientation.signs box30129_12_gram74_right 0 0 4 5 (73909542334549) true = box30129_12_gram90_right := by decide +kernel

private def box30129_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram90_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154))).map Grid.toRows)
private def box30129_12_gram91_run0 : Option (Grid 12) := box30129_12_gram91_run0Rows.map Grid.ofRows
private theorem box30129_12_gram91_run0_eq : (box30129_12_gram90_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154)) = box30129_12_gram91_run0 := by decide +kernel

private theorem box30129_12_gram91_run : box30129_12_gram90_left.bind (run row30129Orientation.signs 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154) = box30129_12_gram91_run0 :=
  box30129_12_gram91_run0_eq

def box30129_12_gram91 : Tree 12 := .close 15 0xb784b7548754549174b9b487b784b754875491545491b495b48575949154
private theorem box30129_12_gram91_checked : box30129_12_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram91_run (by decide +kernel)

private def box30129_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram90_right.bind (run row30129Orientation.signs 2 0xb4859154))).map Grid.toRows)
private def box30129_12_gram92_run0 : Option (Grid 12) := box30129_12_gram92_run0Rows.map Grid.ofRows
private theorem box30129_12_gram92_run0_eq : (box30129_12_gram90_right.bind (run row30129Orientation.signs 2 0xb4859154)) = box30129_12_gram92_run0 := by decide +kernel

private theorem box30129_12_gram92_run : box30129_12_gram90_right.bind (run row30129Orientation.signs 2 0xb4859154) = box30129_12_gram92_run0 :=
  box30129_12_gram92_run0_eq

private def box30129_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram92_run0 0 0 2 8 (-103899361910065) false).map Grid.toRows)
private def box30129_12_gram92_left : Option (Grid 12) := box30129_12_gram92_leftRows.map Grid.ofRows
private theorem box30129_12_gram92_left_eq : splitChild? row30129Orientation.signs box30129_12_gram92_run0 0 0 2 8 (-103899361910065) false = box30129_12_gram92_left := by decide +kernel

private def box30129_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram92_run0 0 0 2 8 (-103899361910065) true).map Grid.toRows)
private def box30129_12_gram92_right : Option (Grid 12) := box30129_12_gram92_rightRows.map Grid.ofRows
private theorem box30129_12_gram92_right_eq : splitChild? row30129Orientation.signs box30129_12_gram92_run0 0 0 2 8 (-103899361910065) true = box30129_12_gram92_right := by decide +kernel

private def box30129_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram92_left.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_12_gram93_run0 : Option (Grid 12) := box30129_12_gram93_run0Rows.map Grid.ofRows
private theorem box30129_12_gram93_run0_eq : (box30129_12_gram92_left.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_12_gram93_run0 := by decide +kernel

private theorem box30129_12_gram93_run : box30129_12_gram92_left.bind (run row30129Orientation.signs 2 0x65828652) = box30129_12_gram93_run0 :=
  box30129_12_gram93_run0_eq

private def box30129_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram93_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram93_left : Option (Grid 12) := box30129_12_gram93_leftRows.map Grid.ofRows
private theorem box30129_12_gram93_left_eq : splitChild? row30129Orientation.signs box30129_12_gram93_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram93_left := by decide +kernel

private def box30129_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram93_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram93_right : Option (Grid 12) := box30129_12_gram93_rightRows.map Grid.ofRows
private theorem box30129_12_gram93_right_eq : splitChild? row30129Orientation.signs box30129_12_gram93_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram93_right := by decide +kernel

private def box30129_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram93_left.bind (run row30129Orientation.signs 26 0x86b52194658242b886b5658286b5658286b5b265658286b5658286b5658286b56582425186b52194658242b886b5b485b2856582))).map Grid.toRows)
private def box30129_12_gram94_run0 : Option (Grid 12) := box30129_12_gram94_run0Rows.map Grid.ofRows
private theorem box30129_12_gram94_run0_eq : (box30129_12_gram93_left.bind (run row30129Orientation.signs 26 0x86b52194658242b886b5658286b5658286b5b265658286b5658286b5658286b56582425186b52194658242b886b5b485b2856582)) = box30129_12_gram94_run0 := by decide +kernel

private theorem box30129_12_gram94_run : box30129_12_gram93_left.bind (run row30129Orientation.signs 26 0x86b52194658242b886b5658286b5658286b5b265658286b5658286b5658286b56582425186b52194658242b886b5b485b2856582) = box30129_12_gram94_run0 :=
  box30129_12_gram94_run0_eq

private def box30129_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram94_run0 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram94_left : Option (Grid 12) := box30129_12_gram94_leftRows.map Grid.ofRows
private theorem box30129_12_gram94_left_eq : splitChild? row30129Orientation.signs box30129_12_gram94_run0 0 0 4 5 (95538004748940) false = box30129_12_gram94_left := by decide +kernel

private def box30129_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram94_run0 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram94_right : Option (Grid 12) := box30129_12_gram94_rightRows.map Grid.ofRows
private theorem box30129_12_gram94_right_eq : splitChild? row30129Orientation.signs box30129_12_gram94_run0 0 0 4 5 (95538004748940) true = box30129_12_gram94_right := by decide +kernel

private def box30129_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram94_left.bind (run row30129Orientation.signs 7 0x5042405150218254215442854251))).map Grid.toRows)
private def box30129_12_gram95_run0 : Option (Grid 12) := box30129_12_gram95_run0Rows.map Grid.ofRows
private theorem box30129_12_gram95_run0_eq : (box30129_12_gram94_left.bind (run row30129Orientation.signs 7 0x5042405150218254215442854251)) = box30129_12_gram95_run0 := by decide +kernel

private theorem box30129_12_gram95_run : box30129_12_gram94_left.bind (run row30129Orientation.signs 7 0x5042405150218254215442854251) = box30129_12_gram95_run0 :=
  box30129_12_gram95_run0_eq

private def box30129_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram95_run0 0 0 2 8 (-121870766011557) false).map Grid.toRows)
private def box30129_12_gram95_left : Option (Grid 12) := box30129_12_gram95_leftRows.map Grid.ofRows
private theorem box30129_12_gram95_left_eq : splitChild? row30129Orientation.signs box30129_12_gram95_run0 0 0 2 8 (-121870766011557) false = box30129_12_gram95_left := by decide +kernel

private def box30129_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram95_run0 0 0 2 8 (-121870766011557) true).map Grid.toRows)
private def box30129_12_gram95_right : Option (Grid 12) := box30129_12_gram95_rightRows.map Grid.ofRows
private theorem box30129_12_gram95_right_eq : splitChild? row30129Orientation.signs box30129_12_gram95_run0 0 0 2 8 (-121870766011557) true = box30129_12_gram95_right := by decide +kernel

private def box30129_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram95_left.bind (run row30129Orientation.signs 32 0x81b661b5b165b184816486546154648281526152864285426451612061ba64b842b886b5ba85a685b4856485b285b1856085b265b184a682658286528152615280528542))).map Grid.toRows)
private def box30129_12_gram96_run0 : Option (Grid 12) := box30129_12_gram96_run0Rows.map Grid.ofRows
private theorem box30129_12_gram96_run0_eq : (box30129_12_gram95_left.bind (run row30129Orientation.signs 32 0x81b661b5b165b184816486546154648281526152864285426451612061ba64b842b886b5ba85a685b4856485b285b1856085b265b184a682658286528152615280528542)) = box30129_12_gram96_run0 := by decide +kernel

private def box30129_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram96_run0.bind (run row30129Orientation.signs 2 0x81b661b5))).map Grid.toRows)
private def box30129_12_gram96_run32 : Option (Grid 12) := box30129_12_gram96_run32Rows.map Grid.ofRows
private theorem box30129_12_gram96_run32_eq : (box30129_12_gram96_run0.bind (run row30129Orientation.signs 2 0x81b661b5)) = box30129_12_gram96_run32 := by decide +kernel

private theorem box30129_12_gram96_run : box30129_12_gram95_left.bind (run row30129Orientation.signs 34 0x81b661b5b165b184816486546154648281526152864285426451612061ba64b842b886b5ba85a685b4856485b285b1856085b265b184a682658286528152615280528542) = box30129_12_gram96_run32 :=
  run_from_eq row30129Orientation.signs 32 2 0x81b661b5b165b184816486546154648281526152864285426451612061ba64b842b886b5ba85a685b4856485b285b1856085b265b184a682658286528152615280528542 box30129_12_gram96_run0_eq (box30129_12_gram96_run32_eq)

def box30129_12_gram96 : Tree 12 := .close 34 0x81b661b5b165b184816486546154648281526152864285426451612061ba64b842b886b5ba85a685b4856485b285b1856085b265b184a682658286528152615280528542
private theorem box30129_12_gram96_checked : box30129_12_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram96_run (by decide +kernel)

private def box30129_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram95_right.bind (run row30129Orientation.signs 6 0xb185b1848154548281528542))).map Grid.toRows)
private def box30129_12_gram97_run0 : Option (Grid 12) := box30129_12_gram97_run0Rows.map Grid.ofRows
private theorem box30129_12_gram97_run0_eq : (box30129_12_gram95_right.bind (run row30129Orientation.signs 6 0xb185b1848154548281528542)) = box30129_12_gram97_run0 := by decide +kernel

private theorem box30129_12_gram97_run : box30129_12_gram95_right.bind (run row30129Orientation.signs 6 0xb185b1848154548281528542) = box30129_12_gram97_run0 :=
  box30129_12_gram97_run0_eq

def box30129_12_gram97 : Tree 12 := .close 6 0xb185b1848154548281528542
private theorem box30129_12_gram97_checked : box30129_12_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram97_run (by decide +kernel)

def box30129_12_gram95 : Tree 12 := .split 7 0x5042405150218254215442854251 2 8 (-121870766011557) box30129_12_gram96 box30129_12_gram97
private theorem box30129_12_gram95_checked : box30129_12_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram95_run box30129_12_gram95_left_eq box30129_12_gram95_right_eq box30129_12_gram96_checked box30129_12_gram97_checked

private def box30129_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram94_right.bind (run row30129Orientation.signs 32 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5b2652194b2846582b4825042405150213120321064b842b8b49886b5b265b2942194658298423120321042b886b5b485b2652194985491546582425131203210))).map Grid.toRows)
private def box30129_12_gram98_run0 : Option (Grid 12) := box30129_12_gram98_run0Rows.map Grid.ofRows
private theorem box30129_12_gram98_run0_eq : (box30129_12_gram94_right.bind (run row30129Orientation.signs 32 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5b2652194b2846582b4825042405150213120321064b842b8b49886b5b265b2942194658298423120321042b886b5b485b2652194985491546582425131203210)) = box30129_12_gram98_run0 := by decide +kernel

private def box30129_12_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram98_run0.bind (run row30129Orientation.signs 32 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5))).map Grid.toRows)
private def box30129_12_gram98_run32 : Option (Grid 12) := box30129_12_gram98_run32Rows.map Grid.ofRows
private theorem box30129_12_gram98_run32_eq : (box30129_12_gram98_run0.bind (run row30129Orientation.signs 32 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5)) = box30129_12_gram98_run32 := by decide +kernel

private def box30129_12_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram98_run32.bind (run row30129Orientation.signs 29 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194))).map Grid.toRows)
private def box30129_12_gram98_run64 : Option (Grid 12) := box30129_12_gram98_run64Rows.map Grid.ofRows
private theorem box30129_12_gram98_run64_eq : (box30129_12_gram98_run32.bind (run row30129Orientation.signs 29 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194)) = box30129_12_gram98_run64 := by decide +kernel

private theorem box30129_12_gram98_run : box30129_12_gram94_right.bind (run row30129Orientation.signs 93 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5b2652194b2846582b4825042405150213120321064b842b8b49886b5b265b2942194658298423120321042b886b5b485b2652194985491546582425131203210) = box30129_12_gram98_run64 :=
  run_from_eq row30129Orientation.signs 32 61 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5b2652194b2846582b4825042405150213120321064b842b8b49886b5b265b2942194658298423120321042b886b5b485b2652194985491546582425131203210 box30129_12_gram98_run0_eq (run_from_eq row30129Orientation.signs 32 29 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5 box30129_12_gram98_run32_eq (box30129_12_gram98_run64_eq))

def box30129_12_gram98 : Tree 12 := .close 93 0x65b1b5616541612064b561b560b5b165b1946154b054b482b562b062406240526542504250b164516450b120612042b864b560b5b265b1942194b284b0546582b482b562b062406260524052504250b142b886b564b5b265b194b284b0546582b482b562b0624062b052603240515021321064b842b886b564b5b2652194b2846582b4825042405150213120321064b842b8b49886b5b265b2942194658298423120321042b886b5b485b2652194985491546582425131203210
private theorem box30129_12_gram98_checked : box30129_12_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram98_run (by decide +kernel)

def box30129_12_gram94 : Tree 12 := .split 26 0x86b52194658242b886b5658286b5658286b5b265658286b5658286b5658286b56582425186b52194658242b886b5b485b2856582 4 5 (95538004748940) box30129_12_gram95 box30129_12_gram98
private theorem box30129_12_gram94_checked : box30129_12_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram94_run box30129_12_gram94_left_eq box30129_12_gram94_right_eq box30129_12_gram95_checked box30129_12_gram98_checked

private def box30129_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram93_right.bind (run row30129Orientation.signs 32 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487b28686b5648598b42194b7546582865242b8b48786b5b265b754658286524251b48786b575b42194b784b7546582865264b842b886b5b485b285b26565828652))).map Grid.toRows)
private def box30129_12_gram99_run0 : Option (Grid 12) := box30129_12_gram99_run0Rows.map Grid.ofRows
private theorem box30129_12_gram99_run0_eq : (box30129_12_gram93_right.bind (run row30129Orientation.signs 32 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487b28686b5648598b42194b7546582865242b8b48786b5b265b754658286524251b48786b575b42194b784b7546582865264b842b886b5b485b285b26565828652)) = box30129_12_gram99_run0 := by decide +kernel

private def box30129_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram99_run0.bind (run row30129Orientation.signs 32 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487))).map Grid.toRows)
private def box30129_12_gram99_run32 : Option (Grid 12) := box30129_12_gram99_run32Rows.map Grid.ofRows
private theorem box30129_12_gram99_run32_eq : (box30129_12_gram99_run0.bind (run row30129Orientation.signs 32 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487)) = box30129_12_gram99_run32 := by decide +kernel

private def box30129_12_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram99_run32.bind (run row30129Orientation.signs 5 0x8165614286b564858194))).map Grid.toRows)
private def box30129_12_gram99_run64 : Option (Grid 12) := box30129_12_gram99_run64Rows.map Grid.ofRows
private theorem box30129_12_gram99_run64_eq : (box30129_12_gram99_run32.bind (run row30129Orientation.signs 5 0x8165614286b564858194)) = box30129_12_gram99_run64 := by decide +kernel

private theorem box30129_12_gram99_run : box30129_12_gram93_right.bind (run row30129Orientation.signs 69 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487b28686b5648598b42194b7546582865242b8b48786b5b265b754658286524251b48786b575b42194b784b7546582865264b842b886b5b485b285b26565828652) = box30129_12_gram99_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487b28686b5648598b42194b7546582865242b8b48786b5b265b754658286524251b48786b575b42194b784b7546582865264b842b886b5b485b285b26565828652 box30129_12_gram99_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487 box30129_12_gram99_run32_eq (box30129_12_gram99_run64_eq))

private def box30129_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram99_run64 0 0 4 5 (95538004748940) false).map Grid.toRows)
private def box30129_12_gram99_left : Option (Grid 12) := box30129_12_gram99_leftRows.map Grid.ofRows
private theorem box30129_12_gram99_left_eq : splitChild? row30129Orientation.signs box30129_12_gram99_run64 0 0 4 5 (95538004748940) false = box30129_12_gram99_left := by decide +kernel

private def box30129_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram99_run64 0 0 4 5 (95538004748940) true).map Grid.toRows)
private def box30129_12_gram99_right : Option (Grid 12) := box30129_12_gram99_rightRows.map Grid.ofRows
private theorem box30129_12_gram99_right_eq : splitChild? row30129Orientation.signs box30129_12_gram99_run64 0 0 4 5 (95538004748940) true = box30129_12_gram99_right := by decide +kernel

private def box30129_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram99_left.bind (run row30129Orientation.signs 14 0x654164b8b487b485618581658194b754875491546152614242519841))).map Grid.toRows)
private def box30129_12_gram100_run0 : Option (Grid 12) := box30129_12_gram100_run0Rows.map Grid.ofRows
private theorem box30129_12_gram100_run0_eq : (box30129_12_gram99_left.bind (run row30129Orientation.signs 14 0x654164b8b487b485618581658194b754875491546152614242519841)) = box30129_12_gram100_run0 := by decide +kernel

private theorem box30129_12_gram100_run : box30129_12_gram99_left.bind (run row30129Orientation.signs 14 0x654164b8b487b485618581658194b754875491546152614242519841) = box30129_12_gram100_run0 :=
  box30129_12_gram100_run0_eq

def box30129_12_gram100 : Tree 12 := .close 14 0x654164b8b487b485618581658194b754875491546152614242519841
private theorem box30129_12_gram100_checked : box30129_12_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram100_run (by decide +kernel)

private def box30129_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram99_right.bind (run row30129Orientation.signs 4 0x8652654264514251))).map Grid.toRows)
private def box30129_12_gram101_run0 : Option (Grid 12) := box30129_12_gram101_run0Rows.map Grid.ofRows
private theorem box30129_12_gram101_run0_eq : (box30129_12_gram99_right.bind (run row30129Orientation.signs 4 0x8652654264514251)) = box30129_12_gram101_run0 := by decide +kernel

private theorem box30129_12_gram101_run : box30129_12_gram99_right.bind (run row30129Orientation.signs 4 0x8652654264514251) = box30129_12_gram101_run0 :=
  box30129_12_gram101_run0_eq

def box30129_12_gram101 : Tree 12 := .close 4 0x8652654264514251
private theorem box30129_12_gram101_checked : box30129_12_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram101_run (by decide +kernel)

def box30129_12_gram99 : Tree 12 := .split 69 0x8165614286b5648581942194658286526152984142b8b28686b5816598b481946582865261526142984142b8b487b28686b56485816575b481942194b754658286526152614242b8b487b28686b5648598b42194b7546582865242b8b48786b5b265b754658286524251b48786b575b42194b784b7546582865264b842b886b5b485b285b26565828652 4 5 (95538004748940) box30129_12_gram100 box30129_12_gram101
private theorem box30129_12_gram99_checked : box30129_12_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram99_run box30129_12_gram99_left_eq box30129_12_gram99_right_eq box30129_12_gram100_checked box30129_12_gram101_checked

def box30129_12_gram93 : Tree 12 := .split 2 0x65828652 5 8 (-56285321149305) box30129_12_gram94 box30129_12_gram99
private theorem box30129_12_gram93_checked : box30129_12_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box30129_12_gram93_run box30129_12_gram93_left_eq box30129_12_gram93_right_eq box30129_12_gram94_checked box30129_12_gram99_checked

private def box30129_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram92_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582))).map Grid.toRows)
private def box30129_12_gram102_run0 : Option (Grid 12) := box30129_12_gram102_run0Rows.map Grid.ofRows
private theorem box30129_12_gram102_run0_eq : (box30129_12_gram92_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582)) = box30129_12_gram102_run0 := by decide +kernel

private theorem box30129_12_gram102_run : box30129_12_gram92_right.bind (run row30129Orientation.signs 6 0x21944251219442b8b2656582) = box30129_12_gram102_run0 :=
  box30129_12_gram102_run0_eq

private def box30129_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram102_run0 0 0 5 8 (-56285321149305) false).map Grid.toRows)
private def box30129_12_gram102_left : Option (Grid 12) := box30129_12_gram102_leftRows.map Grid.ofRows
private theorem box30129_12_gram102_left_eq : splitChild? row30129Orientation.signs box30129_12_gram102_run0 0 0 5 8 (-56285321149305) false = box30129_12_gram102_left := by decide +kernel

private def box30129_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_12_gram102_run0 0 0 5 8 (-56285321149305) true).map Grid.toRows)
private def box30129_12_gram102_right : Option (Grid 12) := box30129_12_gram102_rightRows.map Grid.ofRows
private theorem box30129_12_gram102_right_eq : splitChild? row30129Orientation.signs box30129_12_gram102_run0 0 0 5 8 (-56285321149305) true = box30129_12_gram102_right := by decide +kernel

private def box30129_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram102_left.bind (run row30129Orientation.signs 32 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b18486b26582b56281523120321064b842b8b28581a42194b28486b2a482b5623120321042b82194b284a452425142b8b4982194984242b886b5b485b285a2859852))).map Grid.toRows)
private def box30129_12_gram103_run0 : Option (Grid 12) := box30129_12_gram103_run0Rows.map Grid.ofRows
private theorem box30129_12_gram103_run0_eq : (box30129_12_gram102_left.bind (run row30129Orientation.signs 32 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b18486b26582b56281523120321064b842b8b28581a42194b28486b2a482b5623120321042b82194b284a452425142b8b4982194984242b886b5b485b285a2859852)) = box30129_12_gram103_run0 := by decide +kernel

private def box30129_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram103_run0.bind (run row30129Orientation.signs 32 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b184))).map Grid.toRows)
private def box30129_12_gram103_run32 : Option (Grid 12) := box30129_12_gram103_run32Rows.map Grid.ofRows
private theorem box30129_12_gram103_run32_eq : (box30129_12_gram103_run0.bind (run row30129Orientation.signs 32 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b184)) = box30129_12_gram103_run32 := by decide +kernel

private def box30129_12_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram103_run32.bind (run row30129Orientation.signs 12 0x658486546582864254616451612061baa6b564b560b5ba85))).map Grid.toRows)
private def box30129_12_gram103_run64 : Option (Grid 12) := box30129_12_gram103_run64Rows.map Grid.ofRows
private theorem box30129_12_gram103_run64_eq : (box30129_12_gram103_run32.bind (run row30129Orientation.signs 12 0x658486546582864254616451612061baa6b564b560b5ba85)) = box30129_12_gram103_run64 := by decide +kernel

private theorem box30129_12_gram103_run : box30129_12_gram102_left.bind (run row30129Orientation.signs 76 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b18486b26582b56281523120321064b842b8b28581a42194b28486b2a482b5623120321042b82194b284a452425142b8b4982194984242b886b5b485b285a2859852) = box30129_12_gram103_run64 :=
  run_from_eq row30129Orientation.signs 32 44 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b18486b26582b56281523120321064b842b8b28581a42194b28486b2a482b5623120321042b82194b284a452425142b8b4982194984242b886b5b485b285a2859852 box30129_12_gram103_run0_eq (run_from_eq row30129Orientation.signs 32 12 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b184 box30129_12_gram103_run32_eq (box30129_12_gram103_run64_eq))

def box30129_12_gram103 : Tree 12 := .close 76 0x658486546582864254616451612061baa6b564b560b5ba85b18450b26582b562b06281526152b052605250b1b498b185b2652194b284b18486b26582b562b0628152b052984260325021321042b881b5b2652194b284b18486b26582b56281523120321064b842b8b28581a42194b28486b2a482b5623120321042b82194b284a452425142b8b4982194984242b886b5b485b285a2859852
private theorem box30129_12_gram103_checked : box30129_12_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_12_gram103_run (by decide +kernel)

private def box30129_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_12_gram102_right.bind (run row30129Orientation.signs 11 0xb98498424251984181a4219442b8b485a485b2858152))).map Grid.toRows)
private def box30129_12_gram104_run0 : Option (Grid 12) := box30129_12_gram104_run0Rows.map Grid.ofRows
private theorem box30129_12_gram104_run0_eq : (box30129_12_gram102_right.bind (run row30129Orientation.signs 11 0xb98498424251984181a4219442b8b485a485b2858152)) = box30129_12_gram104_run0 := by decide +kernel

private theorem box30129_12_gram104_run : box30129_12_gram102_right.bind (run row30129Orientation.signs 11 0xb98498424251984181a4219442b8b485a485b2858152) = box30129_12_gram104_run0 :=
  box30129_12_gram104_run0_eq

def box30129_12_gram104 : Tree 12 := .close 11 0xb98498424251984181a4219442b8b485a485b2858152
private theorem box30129_12_gram104_checked : box30129_12_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box30129_12_gram104_run (by decide +kernel)

def box30129_12_gram102 : Tree 12 := .split 6 0x21944251219442b8b2656582 5 8 (-56285321149305) box30129_12_gram103 box30129_12_gram104
private theorem box30129_12_gram102_checked : box30129_12_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram102_run box30129_12_gram102_left_eq box30129_12_gram102_right_eq box30129_12_gram103_checked box30129_12_gram104_checked

def box30129_12_gram92 : Tree 12 := .split 2 0xb4859154 2 8 (-103899361910065) box30129_12_gram93 box30129_12_gram102
private theorem box30129_12_gram92_checked : box30129_12_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram92_run box30129_12_gram92_left_eq box30129_12_gram92_right_eq box30129_12_gram93_checked box30129_12_gram102_checked

def box30129_12_gram90 : Tree 12 := .split 0 0x0 4 5 (73909542334549) box30129_12_gram91 box30129_12_gram92
theorem box30129_12_gram90_checked : box30129_12_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_12_gram90_run box30129_12_gram90_left_eq box30129_12_gram90_right_eq box30129_12_gram91_checked box30129_12_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
