module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram44_left.bind (run row27785Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box27785_14_gram45_run0 : Option (Grid 12) := box27785_14_gram45_run0Rows.map Grid.ofRows
private theorem box27785_14_gram45_run0_eq : (box27785_14_gram44_left.bind (run row27785Orientation.signs 2 0x54314031)) = box27785_14_gram45_run0 := by decide +kernel

private theorem box27785_14_gram45_run : box27785_14_gram44_left.bind (run row27785Orientation.signs 2 0x54314031) = box27785_14_gram45_run0 :=
  box27785_14_gram45_run0_eq

private def box27785_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram45_run0 0 0 4 8 (-79169832016453) false).map Grid.toRows)
private def box27785_14_gram45_left : Option (Grid 12) := box27785_14_gram45_leftRows.map Grid.ofRows
private theorem box27785_14_gram45_left_eq : splitChild? row27785Orientation.signs box27785_14_gram45_run0 0 0 4 8 (-79169832016453) false = box27785_14_gram45_left := by decide +kernel

private def box27785_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram45_run0 0 0 4 8 (-79169832016453) true).map Grid.toRows)
private def box27785_14_gram45_right : Option (Grid 12) := box27785_14_gram45_rightRows.map Grid.ofRows
private theorem box27785_14_gram45_right_eq : splitChild? row27785Orientation.signs box27785_14_gram45_run0 0 0 4 8 (-79169832016453) true = box27785_14_gram45_right := by decide +kernel

private def box27785_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram45_left.bind (run row27785Orientation.signs 2 0xb384b184))).map Grid.toRows)
private def box27785_14_gram46_run0 : Option (Grid 12) := box27785_14_gram46_run0Rows.map Grid.ofRows
private theorem box27785_14_gram46_run0_eq : (box27785_14_gram45_left.bind (run row27785Orientation.signs 2 0xb384b184)) = box27785_14_gram46_run0 := by decide +kernel

private theorem box27785_14_gram46_run : box27785_14_gram45_left.bind (run row27785Orientation.signs 2 0xb384b184) = box27785_14_gram46_run0 :=
  box27785_14_gram46_run0_eq

private def box27785_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram46_run0 0 0 3 4 (97520553502399) false).map Grid.toRows)
private def box27785_14_gram46_left : Option (Grid 12) := box27785_14_gram46_leftRows.map Grid.ofRows
private theorem box27785_14_gram46_left_eq : splitChild? row27785Orientation.signs box27785_14_gram46_run0 0 0 3 4 (97520553502399) false = box27785_14_gram46_left := by decide +kernel

private def box27785_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram46_run0 0 0 3 4 (97520553502399) true).map Grid.toRows)
private def box27785_14_gram46_right : Option (Grid 12) := box27785_14_gram46_rightRows.map Grid.ofRows
private theorem box27785_14_gram46_right_eq : splitChild? row27785Orientation.signs box27785_14_gram46_run0 0 0 3 4 (97520553502399) true = box27785_14_gram46_right := by decide +kernel

private def box27785_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram46_left.bind (run row27785Orientation.signs 30 0x954153417621b4902180a94054a3ba93a043827121808270a9409840a08761a571a4a384a1847084b193a193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_14_gram47_run0 : Option (Grid 12) := box27785_14_gram47_run0Rows.map Grid.ofRows
private theorem box27785_14_gram47_run0_eq : (box27785_14_gram46_left.bind (run row27785Orientation.signs 30 0x954153417621b4902180a94054a3ba93a043827121808270a9409840a08761a571a4a384a1847084b193a193b08391438143a0439043804354314031)) = box27785_14_gram47_run0 := by decide +kernel

private theorem box27785_14_gram47_run : box27785_14_gram46_left.bind (run row27785Orientation.signs 30 0x954153417621b4902180a94054a3ba93a043827121808270a9409840a08761a571a4a384a1847084b193a193b08391438143a0439043804354314031) = box27785_14_gram47_run0 :=
  box27785_14_gram47_run0_eq

private def box27785_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram47_run0 0 0 4 8 (-84208978992227) false).map Grid.toRows)
private def box27785_14_gram47_left : Option (Grid 12) := box27785_14_gram47_leftRows.map Grid.ofRows
private theorem box27785_14_gram47_left_eq : splitChild? row27785Orientation.signs box27785_14_gram47_run0 0 0 4 8 (-84208978992227) false = box27785_14_gram47_left := by decide +kernel

private def box27785_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram47_run0 0 0 4 8 (-84208978992227) true).map Grid.toRows)
private def box27785_14_gram47_right : Option (Grid 12) := box27785_14_gram47_rightRows.map Grid.ofRows
private theorem box27785_14_gram47_right_eq : splitChild? row27785Orientation.signs box27785_14_gram47_run0 0 0 4 8 (-84208978992227) true = box27785_14_gram47_right := by decide +kernel

private def box27785_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram47_left.bind (run row27785Orientation.signs 32 0x852185b981b995b852b621b6b576b176617585a475a454a3b593b193b281827176212180b7a8ba98b398b198617575a471a4ba84a784b384a384a1849843854381438043))).map Grid.toRows)
private def box27785_14_gram48_run0 : Option (Grid 12) := box27785_14_gram48_run0Rows.map Grid.ofRows
private theorem box27785_14_gram48_run0_eq : (box27785_14_gram47_left.bind (run row27785Orientation.signs 32 0x852185b981b995b852b621b6b576b176617585a475a454a3b593b193b281827176212180b7a8ba98b398b198617575a471a4ba84a784b384a384a1849843854381438043)) = box27785_14_gram48_run0 := by decide +kernel

private def box27785_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram48_run0.bind (run row27785Orientation.signs 2 0x852185b9))).map Grid.toRows)
private def box27785_14_gram48_run32 : Option (Grid 12) := box27785_14_gram48_run32Rows.map Grid.ofRows
private theorem box27785_14_gram48_run32_eq : (box27785_14_gram48_run0.bind (run row27785Orientation.signs 2 0x852185b9)) = box27785_14_gram48_run32 := by decide +kernel

private theorem box27785_14_gram48_run : box27785_14_gram47_left.bind (run row27785Orientation.signs 34 0x852185b981b995b852b621b6b576b176617585a475a454a3b593b193b281827176212180b7a8ba98b398b198617575a471a4ba84a784b384a384a1849843854381438043) = box27785_14_gram48_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x852185b981b995b852b621b6b576b176617585a475a454a3b593b193b281827176212180b7a8ba98b398b198617575a471a4ba84a784b384a384a1849843854381438043 box27785_14_gram48_run0_eq (box27785_14_gram48_run32_eq)

def box27785_14_gram48 : Tree 12 := .close 34 0x852185b981b995b852b621b6b576b176617585a475a454a3b593b193b281827176212180b7a8ba98b398b198617575a471a4ba84a784b384a384a1849843854381438043
private theorem box27785_14_gram48_checked : box27785_14_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram48_run (by decide +kernel)

private def box27785_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram47_right.bind (run row27785Orientation.signs 21 0x752152b621b6617575a454a3b593b281827176212180b398b19861a571a4a784a384a184984381438043))).map Grid.toRows)
private def box27785_14_gram49_run0 : Option (Grid 12) := box27785_14_gram49_run0Rows.map Grid.ofRows
private theorem box27785_14_gram49_run0_eq : (box27785_14_gram47_right.bind (run row27785Orientation.signs 21 0x752152b621b6617575a454a3b593b281827176212180b398b19861a571a4a784a384a184984381438043)) = box27785_14_gram49_run0 := by decide +kernel

private theorem box27785_14_gram49_run : box27785_14_gram47_right.bind (run row27785Orientation.signs 21 0x752152b621b6617575a454a3b593b281827176212180b398b19861a571a4a784a384a184984381438043) = box27785_14_gram49_run0 :=
  box27785_14_gram49_run0_eq

def box27785_14_gram49 : Tree 12 := .close 21 0x752152b621b6617575a454a3b593b281827176212180b398b19861a571a4a784a384a184984381438043
private theorem box27785_14_gram49_checked : box27785_14_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram49_run (by decide +kernel)

def box27785_14_gram47 : Tree 12 := .split 30 0x954153417621b4902180a94054a3ba93a043827121808270a9409840a08761a571a4a384a1847084b193a193b08391438143a0439043804354314031 4 8 (-84208978992227) box27785_14_gram48 box27785_14_gram49
private theorem box27785_14_gram47_checked : box27785_14_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram47_run box27785_14_gram47_left_eq box27785_14_gram47_right_eq box27785_14_gram48_checked box27785_14_gram49_checked

private def box27785_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram46_right.bind (run row27785Orientation.signs 32 0x64b795a3b7a8ba84a3849541b490ba40a9409840a3b8ba84a084ba74b083a0438043b7818671a0318031b490b384a1847184b084b193a193b08391438143904380434031))).map Grid.toRows)
private def box27785_14_gram50_run0 : Option (Grid 12) := box27785_14_gram50_run0Rows.map Grid.ofRows
private theorem box27785_14_gram50_run0_eq : (box27785_14_gram46_right.bind (run row27785Orientation.signs 32 0x64b795a3b7a8ba84a3849541b490ba40a9409840a3b8ba84a084ba74b083a0438043b7818671a0318031b490b384a1847184b084b193a193b08391438143904380434031)) = box27785_14_gram50_run0 := by decide +kernel

private def box27785_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram50_run0.bind (run row27785Orientation.signs 2 0x64b795a3))).map Grid.toRows)
private def box27785_14_gram50_run32 : Option (Grid 12) := box27785_14_gram50_run32Rows.map Grid.ofRows
private theorem box27785_14_gram50_run32_eq : (box27785_14_gram50_run0.bind (run row27785Orientation.signs 2 0x64b795a3)) = box27785_14_gram50_run32 := by decide +kernel

private theorem box27785_14_gram50_run : box27785_14_gram46_right.bind (run row27785Orientation.signs 34 0x64b795a3b7a8ba84a3849541b490ba40a9409840a3b8ba84a084ba74b083a0438043b7818671a0318031b490b384a1847184b084b193a193b08391438143904380434031) = box27785_14_gram50_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x64b795a3b7a8ba84a3849541b490ba40a9409840a3b8ba84a084ba74b083a0438043b7818671a0318031b490b384a1847184b084b193a193b08391438143904380434031 box27785_14_gram50_run0_eq (box27785_14_gram50_run32_eq)

private def box27785_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram50_run32 0 0 4 8 (-84208978992227) false).map Grid.toRows)
private def box27785_14_gram50_left : Option (Grid 12) := box27785_14_gram50_leftRows.map Grid.ofRows
private theorem box27785_14_gram50_left_eq : splitChild? row27785Orientation.signs box27785_14_gram50_run32 0 0 4 8 (-84208978992227) false = box27785_14_gram50_left := by decide +kernel

private def box27785_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram50_run32 0 0 4 8 (-84208978992227) true).map Grid.toRows)
private def box27785_14_gram50_right : Option (Grid 12) := box27785_14_gram50_rightRows.map Grid.ofRows
private theorem box27785_14_gram50_right_eq : splitChild? row27785Orientation.signs box27785_14_gram50_run32 0 0 4 8 (-84208978992227) true = box27785_14_gram50_right := by decide +kernel

private def box27785_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram50_left.bind (run row27785Orientation.signs 32 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a8648586b460b485a475a4ba84738495a354a3b193b083a27360726481b4903270ba40a94085a973a471a470a4a784b384a3847384a184b084a084b083984381438043))).map Grid.toRows)
private def box27785_14_gram51_run0 : Option (Grid 12) := box27785_14_gram51_run0Rows.map Grid.ofRows
private theorem box27785_14_gram51_run0_eq : (box27785_14_gram50_left.bind (run row27785Orientation.signs 32 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a8648586b460b485a475a4ba84738495a354a3b193b083a27360726481b4903270ba40a94085a973a471a470a4a784b384a3847384a184b084a084b083984381438043)) = box27785_14_gram51_run0 := by decide +kernel

private def box27785_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram51_run0.bind (run row27785Orientation.signs 27 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a86485))).map Grid.toRows)
private def box27785_14_gram51_run32 : Option (Grid 12) := box27785_14_gram51_run32Rows.map Grid.ofRows
private theorem box27785_14_gram51_run32_eq : (box27785_14_gram51_run0.bind (run row27785Orientation.signs 27 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a86485)) = box27785_14_gram51_run32 := by decide +kernel

private theorem box27785_14_gram51_run : box27785_14_gram50_left.bind (run row27785Orientation.signs 59 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a8648586b460b485a475a4ba84738495a354a3b193b083a27360726481b4903270ba40a94085a973a471a470a4a784b384a3847384a184b084a084b083984381438043) = box27785_14_gram51_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a8648586b460b485a475a4ba84738495a354a3b193b083a27360726481b4903270ba40a94085a973a471a470a4a784b384a3847384a184b084a084b083984381438043 box27785_14_gram51_run0_eq (box27785_14_gram51_run32_eq)

def box27785_14_gram51 : Tree 12 := .close 59 0x706276b0b760762060b4b064607276b164b1648164b7617586b17620617560b464b761a5648586b475a35341a620762085a9b7a8648586b460b485a475a4ba84738495a354a3b193b083a27360726481b4903270ba40a94085a973a471a470a4a784b384a3847384a184b084a084b083984381438043
private theorem box27785_14_gram51_checked : box27785_14_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram51_run (by decide +kernel)

private def box27785_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram50_right.bind (run row27785Orientation.signs 32 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b27195415341b4903270b7a8648586b485a475a4ba847384b08454a3b19360726481b49021808270b39873a471a470a4a784a384b184a184b084a0848193b08398438043))).map Grid.toRows)
private def box27785_14_gram52_run0 : Option (Grid 12) := box27785_14_gram52_run0Rows.map Grid.ofRows
private theorem box27785_14_gram52_run0_eq : (box27785_14_gram50_right.bind (run row27785Orientation.signs 32 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b27195415341b4903270b7a8648586b485a475a4ba847384b08454a3b19360726481b49021808270b39873a471a470a4a784a384b184a184b084a0848193b08398438043)) = box27785_14_gram52_run0 := by decide +kernel

private def box27785_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram52_run0.bind (run row27785Orientation.signs 32 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b2719541))).map Grid.toRows)
private def box27785_14_gram52_run32 : Option (Grid 12) := box27785_14_gram52_run32Rows.map Grid.ofRows
private theorem box27785_14_gram52_run32_eq : (box27785_14_gram52_run0.bind (run row27785Orientation.signs 32 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b2719541)) = box27785_14_gram52_run32 := by decide +kernel

private def box27785_14_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram52_run32.bind (run row27785Orientation.signs 23 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481))).map Grid.toRows)
private def box27785_14_gram52_run64 : Option (Grid 12) := box27785_14_gram52_run64Rows.map Grid.ofRows
private theorem box27785_14_gram52_run64_eq : (box27785_14_gram52_run32.bind (run row27785Orientation.signs 23 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481)) = box27785_14_gram52_run64 := by decide +kernel

private theorem box27785_14_gram52_run : box27785_14_gram50_right.bind (run row27785Orientation.signs 87 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b27195415341b4903270b7a8648586b485a475a4ba847384b08454a3b19360726481b49021808270b39873a471a470a4a784a384b184a184b084a0848193b08398438043) = box27785_14_gram52_run64 :=
  run_from_eq row27785Orientation.signs 32 55 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b27195415341b4903270b7a8648586b485a475a4ba847384b08454a3b19360726481b49021808270b39873a471a470a4a784a384b184a184b084a0848193b08398438043 box27785_14_gram52_run0_eq (run_from_eq row27785Orientation.signs 32 23 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b2719541 box27785_14_gram52_run32_eq (box27785_14_gram52_run64_eq))

def box27785_14_gram52 : Tree 12 := .close 87 0xb7607620b7a870b660b4ba84b084b0646072706276b164817621b490ba4064b761b7617560b4b072753286b16481b261762132a0b7a864b752b6617586b4a253b571b27176216485617586b4ba8461527532b490762085a9b7a852b660b4ba84b08475a352a3a273b571b27195415341b4903270b7a8648586b485a475a4ba847384b08454a3b19360726481b49021808270b39873a471a470a4a784a384b184a184b084a0848193b08398438043
private theorem box27785_14_gram52_checked : box27785_14_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram52_run (by decide +kernel)

def box27785_14_gram50 : Tree 12 := .split 34 0x64b795a3b7a8ba84a3849541b490ba40a9409840a3b8ba84a084ba74b083a0438043b7818671a0318031b490b384a1847184b084b193a193b08391438143904380434031 4 8 (-84208978992227) box27785_14_gram51 box27785_14_gram52
private theorem box27785_14_gram50_checked : box27785_14_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram50_run box27785_14_gram50_left_eq box27785_14_gram50_right_eq box27785_14_gram51_checked box27785_14_gram52_checked

def box27785_14_gram46 : Tree 12 := .split 2 0xb384b184 3 4 (97520553502399) box27785_14_gram47 box27785_14_gram50
private theorem box27785_14_gram46_checked : box27785_14_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram46_run box27785_14_gram46_left_eq box27785_14_gram46_right_eq box27785_14_gram47_checked box27785_14_gram50_checked

private def box27785_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram45_right.bind (run row27785Orientation.signs 13 0x827071a470a4a184a0849840a187a087a784b184708481438043))).map Grid.toRows)
private def box27785_14_gram53_run0 : Option (Grid 12) := box27785_14_gram53_run0Rows.map Grid.ofRows
private theorem box27785_14_gram53_run0_eq : (box27785_14_gram45_right.bind (run row27785Orientation.signs 13 0x827071a470a4a184a0849840a187a087a784b184708481438043)) = box27785_14_gram53_run0 := by decide +kernel

private theorem box27785_14_gram53_run : box27785_14_gram45_right.bind (run row27785Orientation.signs 13 0x827071a470a4a184a0849840a187a087a784b184708481438043) = box27785_14_gram53_run0 :=
  box27785_14_gram53_run0_eq

private def box27785_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram53_run0 0 0 3 4 (97520553502399) false).map Grid.toRows)
private def box27785_14_gram53_left : Option (Grid 12) := box27785_14_gram53_leftRows.map Grid.ofRows
private theorem box27785_14_gram53_left_eq : splitChild? row27785Orientation.signs box27785_14_gram53_run0 0 0 3 4 (97520553502399) false = box27785_14_gram53_left := by decide +kernel

private def box27785_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram53_run0 0 0 3 4 (97520553502399) true).map Grid.toRows)
private def box27785_14_gram53_right : Option (Grid 12) := box27785_14_gram53_rightRows.map Grid.ofRows
private theorem box27785_14_gram53_right_eq : splitChild? row27785Orientation.signs box27785_14_gram53_run0 0 0 3 4 (97520553502399) true = box27785_14_gram53_right := by decide +kernel

private def box27785_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram53_left.bind (run row27785Orientation.signs 26 0x21b66175b281827176212180617575a454a3b1938271762121808270b39861a571a470a4a384a184a08481939843914380435431))).map Grid.toRows)
private def box27785_14_gram54_run0 : Option (Grid 12) := box27785_14_gram54_run0Rows.map Grid.ofRows
private theorem box27785_14_gram54_run0_eq : (box27785_14_gram53_left.bind (run row27785Orientation.signs 26 0x21b66175b281827176212180617575a454a3b1938271762121808270b39861a571a470a4a384a184a08481939843914380435431)) = box27785_14_gram54_run0 := by decide +kernel

private theorem box27785_14_gram54_run : box27785_14_gram53_left.bind (run row27785Orientation.signs 26 0x21b66175b281827176212180617575a454a3b1938271762121808270b39861a571a470a4a384a184a08481939843914380435431) = box27785_14_gram54_run0 :=
  box27785_14_gram54_run0_eq

def box27785_14_gram54 : Tree 12 := .close 26 0x21b66175b281827176212180617575a454a3b1938271762121808270b39861a571a470a4a384a184a08481939843914380435431
private theorem box27785_14_gram54_checked : box27785_14_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram54_run (by decide +kernel)

private def box27785_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram53_right.bind (run row27785Orientation.signs 32 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8a28775a4ba84738454a3b1938271ba90b4902180ba40a940b398b09873a471a470a4b384a384a184b084a0848193b08398439143a04390438043827140312180))).map Grid.toRows)
private def box27785_14_gram55_run0 : Option (Grid 12) := box27785_14_gram55_run0Rows.map Grid.ofRows
private theorem box27785_14_gram55_run0_eq : (box27785_14_gram53_right.bind (run row27785Orientation.signs 32 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8a28775a4ba84738454a3b1938271ba90b4902180ba40a940b398b09873a471a470a4b384a384a184b084a0848193b08398439143a04390438043827140312180)) = box27785_14_gram55_run0 := by decide +kernel

private def box27785_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram55_run0.bind (run row27785Orientation.signs 32 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8))).map Grid.toRows)
private def box27785_14_gram55_run32 : Option (Grid 12) := box27785_14_gram55_run32Rows.map Grid.ofRows
private theorem box27785_14_gram55_run32_eq : (box27785_14_gram55_run0.bind (run row27785Orientation.signs 32 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8)) = box27785_14_gram55_run32 := by decide +kernel

private def box27785_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram55_run32.bind (run row27785Orientation.signs 27 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6))).map Grid.toRows)
private def box27785_14_gram55_run64 : Option (Grid 12) := box27785_14_gram55_run64Rows.map Grid.ofRows
private theorem box27785_14_gram55_run64_eq : (box27785_14_gram55_run32.bind (run row27785Orientation.signs 27 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6)) = box27785_14_gram55_run64 := by decide +kernel

private theorem box27785_14_gram55_run : box27785_14_gram53_right.bind (run row27785Orientation.signs 91 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8a28775a4ba84738454a3b1938271ba90b4902180ba40a940b398b09873a471a470a4b384a384a184b084a0848193b08398439143a04390438043827140312180) = box27785_14_gram55_run64 :=
  run_from_eq row27785Orientation.signs 32 59 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8a28775a4ba84738454a3b1938271ba90b4902180ba40a940b398b09873a471a470a4b384a384a184b084a0848193b08398439143a04390438043827140312180 box27785_14_gram55_run0_eq (run_from_eq row27785Orientation.signs 32 27 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8 box27785_14_gram55_run32_eq (box27785_14_gram55_run64_eq))

def box27785_14_gram55 : Tree 12 := .close 91 0xb084b064607276b1b7816481b4906490964096b864b7b176617560b4b072607286b176b1b7816481b26186217621752164b761b752b6b576b176617586b1b57186217621752152b66175b5717621752152b66175b5717621752152b66152b571752152b675a352a3b281b5718271534121803270b7a8a28775a4ba84738454a3b1938271ba90b4902180ba40a940b398b09873a471a470a4b384a384a184b084a0848193b08398439143a04390438043827140312180
private theorem box27785_14_gram55_checked : box27785_14_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram55_run (by decide +kernel)

def box27785_14_gram53 : Tree 12 := .split 13 0x827071a470a4a184a0849840a187a087a784b184708481438043 3 4 (97520553502399) box27785_14_gram54 box27785_14_gram55
private theorem box27785_14_gram53_checked : box27785_14_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram53_run box27785_14_gram53_left_eq box27785_14_gram53_right_eq box27785_14_gram54_checked box27785_14_gram55_checked

def box27785_14_gram45 : Tree 12 := .split 2 0x54314031 4 8 (-79169832016453) box27785_14_gram46 box27785_14_gram53
theorem box27785_14_gram45_checked : box27785_14_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram45_run box27785_14_gram45_left_eq box27785_14_gram45_right_eq box27785_14_gram46_checked box27785_14_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
