module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram758_run : box27686_20_gram748_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram748_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram748_right

private def box27686_20_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram748_right 0 0 1 7 (-47313374026383) false).map Grid.toRows)
private def box27686_20_gram758_left : Option (Grid 12) := box27686_20_gram758_leftRows.map Grid.ofRows
private theorem box27686_20_gram758_left_eq : splitChild? row27686Orientation.signs box27686_20_gram748_right 0 0 1 7 (-47313374026383) false = box27686_20_gram758_left := by decide +kernel

private def box27686_20_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram748_right 0 0 1 7 (-47313374026383) true).map Grid.toRows)
private def box27686_20_gram758_right : Option (Grid 12) := box27686_20_gram758_rightRows.map Grid.ofRows
private theorem box27686_20_gram758_right_eq : splitChild? row27686Orientation.signs box27686_20_gram748_right 0 0 1 7 (-47313374026383) true = box27686_20_gram758_right := by decide +kernel

private def box27686_20_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram758_left.bind (run row27686Orientation.signs 32 0x87a1874184909840a18771848174807387a18091408184718741903170318490981071949174819397839173807387a180919031403198109174819397839173807387a1809143719810917481939783917343919180981091749783984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_20_gram759_run0 : Option (Grid 12) := box27686_20_gram759_run0Rows.map Grid.ofRows
private theorem box27686_20_gram759_run0_eq : (box27686_20_gram758_left.bind (run row27686Orientation.signs 32 0x87a1874184909840a18771848174807387a18091408184718741903170318490981071949174819397839173807387a180919031403198109174819397839173807387a1809143719810917481939783917343919180981091749783984084a7807387a1a47184717031)) = box27686_20_gram759_run0 := by decide +kernel

private def box27686_20_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram759_run0.bind (run row27686Orientation.signs 21 0x87a1874184909840a18771848174807387a1809140818471874190317031849098107194917481939783))).map Grid.toRows)
private def box27686_20_gram759_run32 : Option (Grid 12) := box27686_20_gram759_run32Rows.map Grid.ofRows
private theorem box27686_20_gram759_run32_eq : (box27686_20_gram759_run0.bind (run row27686Orientation.signs 21 0x87a1874184909840a18771848174807387a1809140818471874190317031849098107194917481939783)) = box27686_20_gram759_run32 := by decide +kernel

private theorem box27686_20_gram759_run : box27686_20_gram758_left.bind (run row27686Orientation.signs 53 0x87a1874184909840a18771848174807387a18091408184718741903170318490981071949174819397839173807387a180919031403198109174819397839173807387a1809143719810917481939783917343919180981091749783984084a7807387a1a47184717031) = box27686_20_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x87a1874184909840a18771848174807387a18091408184718741903170318490981071949174819397839173807387a180919031403198109174819397839173807387a1809143719810917481939783917343919180981091749783984084a7807387a1a47184717031 box27686_20_gram759_run0_eq (box27686_20_gram759_run32_eq)

def box27686_20_gram759 : Tree 12 := .close 53 0x87a1874184909840a18771848174807387a18091408184718741903170318490981071949174819397839173807387a180919031403198109174819397839173807387a1809143719810917481939783917343919180981091749783984084a7807387a1a47184717031
private theorem box27686_20_gram759_checked : box27686_20_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram758_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram759_run (by decide +kernel)

private def box27686_20_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram758_right.bind (run row27686Orientation.signs 3 0x213032102130))).map Grid.toRows)
private def box27686_20_gram760_run0 : Option (Grid 12) := box27686_20_gram760_run0Rows.map Grid.ofRows
private theorem box27686_20_gram760_run0_eq : (box27686_20_gram758_right.bind (run row27686Orientation.signs 3 0x213032102130)) = box27686_20_gram760_run0 := by decide +kernel

private theorem box27686_20_gram760_run : box27686_20_gram758_right.bind (run row27686Orientation.signs 3 0x213032102130) = box27686_20_gram760_run0 :=
  box27686_20_gram760_run0_eq

private def box27686_20_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram760_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram760_left : Option (Grid 12) := box27686_20_gram760_leftRows.map Grid.ofRows
private theorem box27686_20_gram760_left_eq : splitChild? row27686Orientation.signs box27686_20_gram760_run0 0 0 1 10 (47313374026382) false = box27686_20_gram760_left := by decide +kernel

private def box27686_20_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram760_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram760_right : Option (Grid 12) := box27686_20_gram760_rightRows.map Grid.ofRows
private theorem box27686_20_gram760_right_eq : splitChild? row27686Orientation.signs box27686_20_gram760_run0 0 0 1 10 (47313374026382) true = box27686_20_gram760_right := by decide +kernel

private def box27686_20_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram760_left.bind (run row27686Orientation.signs 12 0x2130321021732130321021733210217387a175a1a4713210))).map Grid.toRows)
private def box27686_20_gram761_run0 : Option (Grid 12) := box27686_20_gram761_run0Rows.map Grid.ofRows
private theorem box27686_20_gram761_run0_eq : (box27686_20_gram760_left.bind (run row27686Orientation.signs 12 0x2130321021732130321021733210217387a175a1a4713210)) = box27686_20_gram761_run0 := by decide +kernel

private theorem box27686_20_gram761_run : box27686_20_gram760_left.bind (run row27686Orientation.signs 12 0x2130321021732130321021733210217387a175a1a4713210) = box27686_20_gram761_run0 :=
  box27686_20_gram761_run0_eq

private def box27686_20_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram761_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram761_left : Option (Grid 12) := box27686_20_gram761_leftRows.map Grid.ofRows
private theorem box27686_20_gram761_left_eq : splitChild? row27686Orientation.signs box27686_20_gram761_run0 0 0 3 7 (53227133008841) false = box27686_20_gram761_left := by decide +kernel

private def box27686_20_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram761_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram761_right : Option (Grid 12) := box27686_20_gram761_rightRows.map Grid.ofRows
private theorem box27686_20_gram761_right_eq : splitChild? row27686Orientation.signs box27686_20_gram761_run0 0 0 3 7 (53227133008841) true = box27686_20_gram761_right := by decide +kernel

private def box27686_20_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram761_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b781987163712130321061826372213032106187b794b18491749783b1838673827321737653637287a16371849098302130321084a781732173807376536372703287a12130321081732173))).map Grid.toRows)
private def box27686_20_gram762_run0 : Option (Grid 12) := box27686_20_gram762_run0Rows.map Grid.ofRows
private theorem box27686_20_gram762_run0_eq : (box27686_20_gram761_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b781987163712130321061826372213032106187b794b18491749783b1838673827321737653637287a16371849098302130321084a781732173807376536372703287a12130321081732173)) = box27686_20_gram762_run0 := by decide +kernel

private def box27686_20_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram762_run0.bind (run row27686Orientation.signs 27 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b78198716371213032106182))).map Grid.toRows)
private def box27686_20_gram762_run32 : Option (Grid 12) := box27686_20_gram762_run32Rows.map Grid.ofRows
private theorem box27686_20_gram762_run32_eq : (box27686_20_gram762_run0.bind (run row27686Orientation.signs 27 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b78198716371213032106182)) = box27686_20_gram762_run32 := by decide +kernel

private theorem box27686_20_gram762_run : box27686_20_gram761_left.bind (run row27686Orientation.signs 59 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b781987163712130321061826372213032106187b794b18491749783b1838673827321737653637287a16371849098302130321084a781732173807376536372703287a12130321081732173) = box27686_20_gram762_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b781987163712130321061826372213032106187b794b18491749783b1838673827321737653637287a16371849098302130321084a781732173807376536372703287a12130321081732173 box27686_20_gram762_run0_eq (box27686_20_gram762_run32_eq)

def box27686_20_gram762 : Tree 12 := .close 59 0x31203287218782b6b276763287a16387b786719486739173637276323210638797838673217363727632b781987163712130321061826372213032106187b794b18491749783b1838673827321737653637287a16371849098302130321084a781732173807376536372703287a12130321081732173
private theorem box27686_20_gram762_checked : box27686_20_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram762_run (by decide +kernel)

private def box27686_20_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram761_right.bind (run row27686Orientation.signs 13 0x2130321084a7917497838173987197837653637287a181732173))).map Grid.toRows)
private def box27686_20_gram763_run0 : Option (Grid 12) := box27686_20_gram763_run0Rows.map Grid.ofRows
private theorem box27686_20_gram763_run0_eq : (box27686_20_gram761_right.bind (run row27686Orientation.signs 13 0x2130321084a7917497838173987197837653637287a181732173)) = box27686_20_gram763_run0 := by decide +kernel

private theorem box27686_20_gram763_run : box27686_20_gram761_right.bind (run row27686Orientation.signs 13 0x2130321084a7917497838173987197837653637287a181732173) = box27686_20_gram763_run0 :=
  box27686_20_gram763_run0_eq

private def box27686_20_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram763_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram763_left : Option (Grid 12) := box27686_20_gram763_leftRows.map Grid.ofRows
private theorem box27686_20_gram763_left_eq : splitChild? row27686Orientation.signs box27686_20_gram763_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram763_left := by decide +kernel

private def box27686_20_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram763_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram763_right : Option (Grid 12) := box27686_20_gram763_rightRows.map Grid.ofRows
private theorem box27686_20_gram763_right_eq : splitChild? row27686Orientation.signs box27686_20_gram763_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram763_right := by decide +kernel

private def box27686_20_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram763_left.bind (run row27686Orientation.signs 22 0x987197418194719491748193978391839173817387a1987184719731917497839173817387a184a19871a471))).map Grid.toRows)
private def box27686_20_gram764_run0 : Option (Grid 12) := box27686_20_gram764_run0Rows.map Grid.ofRows
private theorem box27686_20_gram764_run0_eq : (box27686_20_gram763_left.bind (run row27686Orientation.signs 22 0x987197418194719491748193978391839173817387a1987184719731917497839173817387a184a19871a471)) = box27686_20_gram764_run0 := by decide +kernel

private theorem box27686_20_gram764_run : box27686_20_gram763_left.bind (run row27686Orientation.signs 22 0x987197418194719491748193978391839173817387a1987184719731917497839173817387a184a19871a471) = box27686_20_gram764_run0 :=
  box27686_20_gram764_run0_eq

def box27686_20_gram764 : Tree 12 := .close 22 0x987197418194719491748193978391839173817387a1987184719731917497839173817387a184a19871a471
private theorem box27686_20_gram764_checked : box27686_20_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram763_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram764_run (by decide +kernel)

private def box27686_20_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram763_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a58173617321738073a6537653637287a184a1408154718490984021303210b7949783b183817321738073607287a175a184a19871a471a3715371407175417031))).map Grid.toRows)
private def box27686_20_gram765_run0 : Option (Grid 12) := box27686_20_gram765_run0Rows.map Grid.ofRows
private theorem box27686_20_gram765_run0_eq : (box27686_20_gram763_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a58173617321738073a6537653637287a184a1408154718490984021303210b7949783b183817321738073607287a175a184a19871a471a3715371407175417031)) = box27686_20_gram765_run0 := by decide +kernel

private def box27686_20_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram765_run0.bind (run row27686Orientation.signs 28 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a5))).map Grid.toRows)
private def box27686_20_gram765_run32 : Option (Grid 12) := box27686_20_gram765_run32Rows.map Grid.ofRows
private theorem box27686_20_gram765_run32_eq : (box27686_20_gram765_run0.bind (run row27686Orientation.signs 28 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a5)) = box27686_20_gram765_run32 := by decide +kernel

private theorem box27686_20_gram765_run : box27686_20_gram763_right.bind (run row27686Orientation.signs 60 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a58173617321738073a6537653637287a184a1408154718490984021303210b7949783b183817321738073607287a175a184a19871a471a3715371407175417031) = box27686_20_gram765_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a58173617321738073a6537653637287a184a1408154718490984021303210b7949783b183817321738073607287a175a184a19871a471a3715371407175417031 box27686_20_gram765_run0_eq (box27686_20_gram765_run32_eq)

def box27686_20_gram765 : Tree 12 := .close 60 0x31203287218782b6b276867363727632b78132106387b1846372763287a1849098402130321063a86372a6718640213032106187608764a58173617321738073a6537653637287a184a1408154718490984021303210b7949783b183817321738073607287a175a184a19871a471a3715371407175417031
private theorem box27686_20_gram765_checked : box27686_20_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram763_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram765_run (by decide +kernel)

def box27686_20_gram763 : Tree 12 := .split 13 0x2130321084a7917497838173987197837653637287a181732173 1 7 (-35859546445317) box27686_20_gram764 box27686_20_gram765
private theorem box27686_20_gram763_checked : box27686_20_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram761_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram763_run box27686_20_gram763_left_eq box27686_20_gram763_right_eq box27686_20_gram764_checked box27686_20_gram765_checked

def box27686_20_gram761 : Tree 12 := .split 12 0x2130321021732130321021733210217387a175a1a4713210 3 7 (53227133008841) box27686_20_gram762 box27686_20_gram763
private theorem box27686_20_gram761_checked : box27686_20_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram761_run box27686_20_gram761_left_eq box27686_20_gram761_right_eq box27686_20_gram762_checked box27686_20_gram763_checked

private def box27686_20_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram760_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_20_gram766_run0 : Option (Grid 12) := box27686_20_gram766_run0Rows.map Grid.ofRows
private theorem box27686_20_gram766_run0_eq : (box27686_20_gram760_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_20_gram766_run0 := by decide +kernel

private theorem box27686_20_gram766_run : box27686_20_gram760_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_20_gram766_run0 :=
  box27686_20_gram766_run0_eq

private def box27686_20_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram766_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram766_left : Option (Grid 12) := box27686_20_gram766_leftRows.map Grid.ofRows
private theorem box27686_20_gram766_left_eq : splitChild? row27686Orientation.signs box27686_20_gram766_run0 0 0 3 7 (53227133008841) false = box27686_20_gram766_left := by decide +kernel

private def box27686_20_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram766_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram766_right : Option (Grid 12) := box27686_20_gram766_rightRows.map Grid.ofRows
private theorem box27686_20_gram766_right_eq : splitChild? row27686Orientation.signs box27686_20_gram766_run0 0 0 3 7 (53227133008841) true = box27686_20_gram766_right := by decide +kernel

private def box27686_20_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram766_left.bind (run row27686Orientation.signs 32 0x63723210217376536372983021303210217380737653637270322130321021732130321021303210217387a1213032108173217387a1817387a121303210217353717031))).map Grid.toRows)
private def box27686_20_gram767_run0 : Option (Grid 12) := box27686_20_gram767_run0Rows.map Grid.ofRows
private theorem box27686_20_gram767_run0_eq : (box27686_20_gram766_left.bind (run row27686Orientation.signs 32 0x63723210217376536372983021303210217380737653637270322130321021732130321021303210217387a1213032108173217387a1817387a121303210217353717031)) = box27686_20_gram767_run0 := by decide +kernel

private def box27686_20_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram767_run0.bind (run row27686Orientation.signs 2 0x63723210))).map Grid.toRows)
private def box27686_20_gram767_run32 : Option (Grid 12) := box27686_20_gram767_run32Rows.map Grid.ofRows
private theorem box27686_20_gram767_run32_eq : (box27686_20_gram767_run0.bind (run row27686Orientation.signs 2 0x63723210)) = box27686_20_gram767_run32 := by decide +kernel

private theorem box27686_20_gram767_run : box27686_20_gram766_left.bind (run row27686Orientation.signs 34 0x63723210217376536372983021303210217380737653637270322130321021732130321021303210217387a1213032108173217387a1817387a121303210217353717031) = box27686_20_gram767_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63723210217376536372983021303210217380737653637270322130321021732130321021303210217387a1213032108173217387a1817387a121303210217353717031 box27686_20_gram767_run0_eq (box27686_20_gram767_run32_eq)

private def box27686_20_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram767_run32 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram767_left : Option (Grid 12) := box27686_20_gram767_leftRows.map Grid.ofRows
private theorem box27686_20_gram767_left_eq : splitChild? row27686Orientation.signs box27686_20_gram767_run32 0 0 1 7 (-35859546445317) false = box27686_20_gram767_left := by decide +kernel

private def box27686_20_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram767_run32 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram767_right : Option (Grid 12) := box27686_20_gram767_rightRows.map Grid.ofRows
private theorem box27686_20_gram767_right_eq : splitChild? row27686Orientation.signs box27686_20_gram767_run32 0 0 1 7 (-35859546445317) true = box27686_20_gram767_right := by decide +kernel

private def box27686_20_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram767_left.bind (run row27686Orientation.signs 32 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493a9839783527387a184a1987154715371437197319031862184909180981043a7917497838673a2738273817361738073a653765387a175a1a471a37163717031))).map Grid.toRows)
private def box27686_20_gram768_run0 : Option (Grid 12) := box27686_20_gram768_run0Rows.map Grid.ofRows
private theorem box27686_20_gram768_run0_eq : (box27686_20_gram767_left.bind (run row27686Orientation.signs 32 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493a9839783527387a184a1987154715371437197319031862184909180981043a7917497838673a2738273817361738073a653765387a175a1a471a37163717031)) = box27686_20_gram768_run0 := by decide +kernel

private def box27686_20_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram768_run0.bind (run row27686Orientation.signs 32 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493))).map Grid.toRows)
private def box27686_20_gram768_run32 : Option (Grid 12) := box27686_20_gram768_run32Rows.map Grid.ofRows
private theorem box27686_20_gram768_run32_eq : (box27686_20_gram768_run0.bind (run row27686Orientation.signs 32 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493)) = box27686_20_gram768_run32 := by decide +kernel

private def box27686_20_gram768_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram768_run32.bind (run row27686Orientation.signs 7 0xb764b493b7836453b36263527632))).map Grid.toRows)
private def box27686_20_gram768_run64 : Option (Grid 12) := box27686_20_gram768_run64Rows.map Grid.ofRows
private theorem box27686_20_gram768_run64_eq : (box27686_20_gram768_run32.bind (run row27686Orientation.signs 7 0xb764b493b7836453b36263527632)) = box27686_20_gram768_run64 := by decide +kernel

private theorem box27686_20_gram768_run : box27686_20_gram767_left.bind (run row27686Orientation.signs 71 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493a9839783527387a184a1987154715371437197319031862184909180981043a7917497838673a2738273817361738073a653765387a175a1a471a37163717031) = box27686_20_gram768_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493a9839783527387a184a1987154715371437197319031862184909180981043a7917497838673a2738273817361738073a653765387a175a1a471a37163717031 box27686_20_gram768_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493 box27686_20_gram768_run32_eq (box27686_20_gram768_run64_eq))

def box27686_20_gram768 : Tree 12 := .close 71 0xb764b493b7836453b36263527632643287a1b2a1ba81645163b961a996b8b398b198a685b184a974b193819386735273917363527632987185415341973142319180981063b996b8b39891748493a9839783527387a184a1987154715371437197319031862184909180981043a7917497838673a2738273817361738073a653765387a175a1a471a37163717031
private theorem box27686_20_gram768_checked : box27686_20_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram767_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram768_run (by decide +kernel)

private def box27686_20_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram767_right.bind (run row27686Orientation.signs 31 0x817661a5a6757563a6327632321063876352763287a1637181736182a271862121303210827352736352615287a153712130321052738173217375a1a371))).map Grid.toRows)
private def box27686_20_gram769_run0 : Option (Grid 12) := box27686_20_gram769_run0Rows.map Grid.ofRows
private theorem box27686_20_gram769_run0_eq : (box27686_20_gram767_right.bind (run row27686Orientation.signs 31 0x817661a5a6757563a6327632321063876352763287a1637181736182a271862121303210827352736352615287a153712130321052738173217375a1a371)) = box27686_20_gram769_run0 := by decide +kernel

private theorem box27686_20_gram769_run : box27686_20_gram767_right.bind (run row27686Orientation.signs 31 0x817661a5a6757563a6327632321063876352763287a1637181736182a271862121303210827352736352615287a153712130321052738173217375a1a371) = box27686_20_gram769_run0 :=
  box27686_20_gram769_run0_eq

def box27686_20_gram769 : Tree 12 := .close 31 0x817661a5a6757563a6327632321063876352763287a1637181736182a271862121303210827352736352615287a153712130321052738173217375a1a371
private theorem box27686_20_gram769_checked : box27686_20_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram767_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram769_run (by decide +kernel)

def box27686_20_gram767 : Tree 12 := .split 34 0x63723210217376536372983021303210217380737653637270322130321021732130321021303210217387a1213032108173217387a1817387a121303210217353717031 1 7 (-35859546445317) box27686_20_gram768 box27686_20_gram769
private theorem box27686_20_gram767_checked : box27686_20_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram767_run box27686_20_gram767_left_eq box27686_20_gram767_right_eq box27686_20_gram768_checked box27686_20_gram769_checked

private def box27686_20_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram766_right.bind (run row27686Orientation.signs 21 0x9830321021738073637287a121303210817321737653637287a1213032108173217387a1321021737031))).map Grid.toRows)
private def box27686_20_gram770_run0 : Option (Grid 12) := box27686_20_gram770_run0Rows.map Grid.ofRows
private theorem box27686_20_gram770_run0_eq : (box27686_20_gram766_right.bind (run row27686Orientation.signs 21 0x9830321021738073637287a121303210817321737653637287a1213032108173217387a1321021737031)) = box27686_20_gram770_run0 := by decide +kernel

private theorem box27686_20_gram770_run : box27686_20_gram766_right.bind (run row27686Orientation.signs 21 0x9830321021738073637287a121303210817321737653637287a1213032108173217387a1321021737031) = box27686_20_gram770_run0 :=
  box27686_20_gram770_run0_eq

private def box27686_20_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram770_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram770_left : Option (Grid 12) := box27686_20_gram770_leftRows.map Grid.ofRows
private theorem box27686_20_gram770_left_eq : splitChild? row27686Orientation.signs box27686_20_gram770_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram770_left := by decide +kernel

private def box27686_20_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram770_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram770_right : Option (Grid 12) := box27686_20_gram770_rightRows.map Grid.ofRows
private theorem box27686_20_gram770_right_eq : splitChild? row27686Orientation.signs box27686_20_gram770_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram770_right := by decide +kernel

private def box27686_20_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram770_left.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a591748493819397836473a2739173817321738073a653637287a184a1987154715371437197314031321084a743a791749783817321737653607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_20_gram771_run0 : Option (Grid 12) := box27686_20_gram771_run0Rows.map Grid.ofRows
private theorem box27686_20_gram771_run0_eq : (box27686_20_gram770_left.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a591748493819397836473a2739173817321738073a653637287a184a1987154715371437197314031321084a743a791749783817321737653607287a175a1a471a371537143717031)) = box27686_20_gram771_run0 := by decide +kernel

private def box27686_20_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram771_run0.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a59174849381939783))).map Grid.toRows)
private def box27686_20_gram771_run32 : Option (Grid 12) := box27686_20_gram771_run32Rows.map Grid.ofRows
private theorem box27686_20_gram771_run32_eq : (box27686_20_gram771_run0.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a59174849381939783)) = box27686_20_gram771_run32 := by decide +kernel

private def box27686_20_gram771_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram771_run32.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a481987184718741854197318490))).map Grid.toRows)
private def box27686_20_gram771_run64 : Option (Grid 12) := box27686_20_gram771_run64Rows.map Grid.ofRows
private theorem box27686_20_gram771_run64_eq : (box27686_20_gram771_run32.bind (run row27686Orientation.signs 32 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a481987184718741854197318490)) = box27686_20_gram771_run64 := by decide +kernel

private def box27686_20_gram771_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram771_run64.bind (run row27686Orientation.signs 4 0xb362635253413210))).map Grid.toRows)
private def box27686_20_gram771_run96 : Option (Grid 12) := box27686_20_gram771_run96Rows.map Grid.ofRows
private theorem box27686_20_gram771_run96_eq : (box27686_20_gram771_run64.bind (run row27686Orientation.signs 4 0xb362635253413210)) = box27686_20_gram771_run96 := by decide +kernel

private theorem box27686_20_gram771_run : box27686_20_gram770_left.bind (run row27686Orientation.signs 100 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a591748493819397836473a2739173817321738073a653637287a184a1987154715371437197314031321084a743a791749783817321737653607287a175a1a471a371537143717031) = box27686_20_gram771_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a591748493819397836473a2739173817321738073a653637287a184a1987154715371437197314031321084a743a791749783817321737653607287a175a1a471a371537143717031 box27686_20_gram771_run0_eq (run_from_eq row27686Orientation.signs 32 36 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a59174849381939783 box27686_20_gram771_run32_eq (run_from_eq row27686Orientation.signs 32 4 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a481987184718741854197318490 box27686_20_gram771_run64_eq (box27686_20_gram771_run96_eq)))

def box27686_20_gram771 : Tree 12 := .close 100 0xb36263525341321063b996b8b398218782b652b67194b2848193978391838673827352734273817321736372763287a154a1b2a1ba81b581b481a4819871847187418541973184909840321063b996b8b398b198b1849174b19381939783917381732173807387a18091987184715341973142319031403186403210b39864a591748493819397836473a2739173817321738073a653637287a184a1987154715371437197314031321084a743a791749783817321737653607287a175a1a471a371537143717031
private theorem box27686_20_gram771_checked : box27686_20_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram770_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram771_run (by decide +kernel)

private def box27686_20_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram770_right.bind (run row27686Orientation.signs 16 0x6372321021303210817321737653637287a185715371213032108173217375a1))).map Grid.toRows)
private def box27686_20_gram772_run0 : Option (Grid 12) := box27686_20_gram772_run0Rows.map Grid.ofRows
private theorem box27686_20_gram772_run0_eq : (box27686_20_gram770_right.bind (run row27686Orientation.signs 16 0x6372321021303210817321737653637287a185715371213032108173217375a1)) = box27686_20_gram772_run0 := by decide +kernel

private theorem box27686_20_gram772_run : box27686_20_gram770_right.bind (run row27686Orientation.signs 16 0x6372321021303210817321737653637287a185715371213032108173217375a1) = box27686_20_gram772_run0 :=
  box27686_20_gram772_run0_eq

private def box27686_20_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram772_run0 0 0 1 10 (58767201607448) false).map Grid.toRows)
private def box27686_20_gram772_left : Option (Grid 12) := box27686_20_gram772_leftRows.map Grid.ofRows
private theorem box27686_20_gram772_left_eq : splitChild? row27686Orientation.signs box27686_20_gram772_run0 0 0 1 10 (58767201607448) false = box27686_20_gram772_left := by decide +kernel

private def box27686_20_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram772_run0 0 0 1 10 (58767201607448) true).map Grid.toRows)
private def box27686_20_gram772_right : Option (Grid 12) := box27686_20_gram772_rightRows.map Grid.ofRows
private theorem box27686_20_gram772_right_eq : splitChild? row27686Orientation.signs box27686_20_gram772_run0 0 0 1 10 (58767201607448) true = box27686_20_gram772_right := by decide +kernel

private def box27686_20_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram772_left.bind (run row27686Orientation.signs 32 0x21862185617582658673856286526352763263875286826586738573827352736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a371))).map Grid.toRows)
private def box27686_20_gram773_run0 : Option (Grid 12) := box27686_20_gram773_run0Rows.map Grid.ofRows
private theorem box27686_20_gram773_run0_eq : (box27686_20_gram772_left.bind (run row27686Orientation.signs 32 0x21862185617582658673856286526352763263875286826586738573827352736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a371)) = box27686_20_gram773_run0 := by decide +kernel

private theorem box27686_20_gram773_run : box27686_20_gram772_left.bind (run row27686Orientation.signs 32 0x21862185617582658673856286526352763263875286826586738573827352736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a371) = box27686_20_gram773_run0 :=
  box27686_20_gram773_run0_eq

def box27686_20_gram773 : Tree 12 := .close 32 0x21862185617582658673856286526352763263875286826586738573827352736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a371
private theorem box27686_20_gram773_checked : box27686_20_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram773_run (by decide +kernel)

private def box27686_20_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram772_right.bind (run row27686Orientation.signs 21 0x856286525286826586738573827352736352763287a185a16371537161a5a6855273817387a185a175a1))).map Grid.toRows)
private def box27686_20_gram774_run0 : Option (Grid 12) := box27686_20_gram774_run0Rows.map Grid.ofRows
private theorem box27686_20_gram774_run0_eq : (box27686_20_gram772_right.bind (run row27686Orientation.signs 21 0x856286525286826586738573827352736352763287a185a16371537161a5a6855273817387a185a175a1)) = box27686_20_gram774_run0 := by decide +kernel

private theorem box27686_20_gram774_run : box27686_20_gram772_right.bind (run row27686Orientation.signs 21 0x856286525286826586738573827352736352763287a185a16371537161a5a6855273817387a185a175a1) = box27686_20_gram774_run0 :=
  box27686_20_gram774_run0_eq

def box27686_20_gram774 : Tree 12 := .close 21 0x856286525286826586738573827352736352763287a185a16371537161a5a6855273817387a185a175a1
private theorem box27686_20_gram774_checked : box27686_20_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram774_run (by decide +kernel)

def box27686_20_gram772 : Tree 12 := .split 16 0x6372321021303210817321737653637287a185715371213032108173217375a1 1 10 (58767201607448) box27686_20_gram773 box27686_20_gram774
private theorem box27686_20_gram772_checked : box27686_20_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram770_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram772_run box27686_20_gram772_left_eq box27686_20_gram772_right_eq box27686_20_gram773_checked box27686_20_gram774_checked

def box27686_20_gram770 : Tree 12 := .split 21 0x9830321021738073637287a121303210817321737653637287a1213032108173217387a1321021737031 1 7 (-35859546445317) box27686_20_gram771 box27686_20_gram772
private theorem box27686_20_gram770_checked : box27686_20_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram766_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram770_run box27686_20_gram770_left_eq box27686_20_gram770_right_eq box27686_20_gram771_checked box27686_20_gram772_checked

def box27686_20_gram766 : Tree 12 := .split 1 0x75a1 3 7 (53227133008841) box27686_20_gram767 box27686_20_gram770
private theorem box27686_20_gram766_checked : box27686_20_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram766_run box27686_20_gram766_left_eq box27686_20_gram766_right_eq box27686_20_gram767_checked box27686_20_gram770_checked

def box27686_20_gram760 : Tree 12 := .split 3 0x213032102130 1 10 (47313374026382) box27686_20_gram761 box27686_20_gram766
private theorem box27686_20_gram760_checked : box27686_20_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram758_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram760_run box27686_20_gram760_left_eq box27686_20_gram760_right_eq box27686_20_gram761_checked box27686_20_gram766_checked

def box27686_20_gram758 : Tree 12 := .split 0 0x0 1 7 (-47313374026383) box27686_20_gram759 box27686_20_gram760
theorem box27686_20_gram758_checked : box27686_20_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram748_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram758_run box27686_20_gram758_left_eq box27686_20_gram758_right_eq box27686_20_gram759_checked box27686_20_gram760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
