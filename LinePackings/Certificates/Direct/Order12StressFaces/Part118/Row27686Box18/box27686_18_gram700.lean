module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram692_right.bind (run row27686Orientation.signs 3 0x817387a12130))).map Grid.toRows)
private def box27686_18_gram700_run0 : Option (Grid 12) := box27686_18_gram700_run0Rows.map Grid.ofRows
private theorem box27686_18_gram700_run0_eq : (box27686_18_gram692_right.bind (run row27686Orientation.signs 3 0x817387a12130)) = box27686_18_gram700_run0 := by decide +kernel

private theorem box27686_18_gram700_run : box27686_18_gram692_right.bind (run row27686Orientation.signs 3 0x817387a12130) = box27686_18_gram700_run0 :=
  box27686_18_gram700_run0_eq

private def box27686_18_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram700_run0 0 0 1 7 (-46314921535972) false).map Grid.toRows)
private def box27686_18_gram700_left : Option (Grid 12) := box27686_18_gram700_leftRows.map Grid.ofRows
private theorem box27686_18_gram700_left_eq : splitChild? row27686Orientation.signs box27686_18_gram700_run0 0 0 1 7 (-46314921535972) false = box27686_18_gram700_left := by decide +kernel

private def box27686_18_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram700_run0 0 0 1 7 (-46314921535972) true).map Grid.toRows)
private def box27686_18_gram700_right : Option (Grid 12) := box27686_18_gram700_rightRows.map Grid.ofRows
private theorem box27686_18_gram700_right_eq : splitChild? row27686Orientation.signs box27686_18_gram700_run0 0 0 1 7 (-46314921535972) true = box27686_18_gram700_right := by decide +kernel

private def box27686_18_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram700_left.bind (run row27686Orientation.signs 32 0x817487a184909840a187718481939173807387a180914081847187419031849098109174819397839173807387a184a18091a481903140318490981084a7917481939783917387a14391903191809810917497838173984084a7807387a1a471847143717031))).map Grid.toRows)
private def box27686_18_gram701_run0 : Option (Grid 12) := box27686_18_gram701_run0Rows.map Grid.ofRows
private theorem box27686_18_gram701_run0_eq : (box27686_18_gram700_left.bind (run row27686Orientation.signs 32 0x817487a184909840a187718481939173807387a180914081847187419031849098109174819397839173807387a184a18091a481903140318490981084a7917481939783917387a14391903191809810917497838173984084a7807387a1a471847143717031)) = box27686_18_gram701_run0 := by decide +kernel

private def box27686_18_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram701_run0.bind (run row27686Orientation.signs 19 0x817487a184909840a187718481939173807387a1809140818471874190318490981091748193))).map Grid.toRows)
private def box27686_18_gram701_run32 : Option (Grid 12) := box27686_18_gram701_run32Rows.map Grid.ofRows
private theorem box27686_18_gram701_run32_eq : (box27686_18_gram701_run0.bind (run row27686Orientation.signs 19 0x817487a184909840a187718481939173807387a1809140818471874190318490981091748193)) = box27686_18_gram701_run32 := by decide +kernel

private theorem box27686_18_gram701_run : box27686_18_gram700_left.bind (run row27686Orientation.signs 51 0x817487a184909840a187718481939173807387a180914081847187419031849098109174819397839173807387a184a18091a481903140318490981084a7917481939783917387a14391903191809810917497838173984084a7807387a1a471847143717031) = box27686_18_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x817487a184909840a187718481939173807387a180914081847187419031849098109174819397839173807387a184a18091a481903140318490981084a7917481939783917387a14391903191809810917497838173984084a7807387a1a471847143717031 box27686_18_gram701_run0_eq (box27686_18_gram701_run32_eq)

def box27686_18_gram701 : Tree 12 := .close 51 0x817487a184909840a187718481939173807387a180914081847187419031849098109174819397839173807387a184a18091a481903140318490981084a7917481939783917387a14391903191809810917497838173984084a7807387a1a471847143717031
private theorem box27686_18_gram701_checked : box27686_18_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram701_run (by decide +kernel)

private def box27686_18_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram700_right.bind (run row27686Orientation.signs 4 0x9230321021733210))).map Grid.toRows)
private def box27686_18_gram702_run0 : Option (Grid 12) := box27686_18_gram702_run0Rows.map Grid.ofRows
private theorem box27686_18_gram702_run0_eq : (box27686_18_gram700_right.bind (run row27686Orientation.signs 4 0x9230321021733210)) = box27686_18_gram702_run0 := by decide +kernel

private theorem box27686_18_gram702_run : box27686_18_gram700_right.bind (run row27686Orientation.signs 4 0x9230321021733210) = box27686_18_gram702_run0 :=
  box27686_18_gram702_run0_eq

private def box27686_18_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram702_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram702_left : Option (Grid 12) := box27686_18_gram702_leftRows.map Grid.ofRows
private theorem box27686_18_gram702_left_eq : splitChild? row27686Orientation.signs box27686_18_gram702_run0 0 0 1 10 (46314921535971) false = box27686_18_gram702_left := by decide +kernel

private def box27686_18_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram702_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram702_right : Option (Grid 12) := box27686_18_gram702_rightRows.map Grid.ofRows
private theorem box27686_18_gram702_right_eq : splitChild? row27686Orientation.signs box27686_18_gram702_run0 0 0 1 10 (46314921535971) true = box27686_18_gram702_right := by decide +kernel

private def box27686_18_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram702_left.bind (run row27686Orientation.signs 11 0x21303210217387a16371213032108173217375a1a471))).map Grid.toRows)
private def box27686_18_gram703_run0 : Option (Grid 12) := box27686_18_gram703_run0Rows.map Grid.ofRows
private theorem box27686_18_gram703_run0_eq : (box27686_18_gram702_left.bind (run row27686Orientation.signs 11 0x21303210217387a16371213032108173217375a1a471)) = box27686_18_gram703_run0 := by decide +kernel

private theorem box27686_18_gram703_run : box27686_18_gram702_left.bind (run row27686Orientation.signs 11 0x21303210217387a16371213032108173217375a1a471) = box27686_18_gram703_run0 :=
  box27686_18_gram703_run0_eq

private def box27686_18_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram703_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram703_left : Option (Grid 12) := box27686_18_gram703_leftRows.map Grid.ofRows
private theorem box27686_18_gram703_left_eq : splitChild? row27686Orientation.signs box27686_18_gram703_run0 0 0 3 7 (52482361949914) false = box27686_18_gram703_left := by decide +kernel

private def box27686_18_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram703_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram703_right : Option (Grid 12) := box27686_18_gram703_rightRows.map Grid.ofRows
private theorem box27686_18_gram703_right_eq : splitChild? row27686Orientation.signs box27686_18_gram703_run0 0 0 3 7 (52482361949914) true = box27686_18_gram703_right := by decide +kernel

private def box27686_18_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram703_left.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b78686738173617321736372763254712130321063877194867391732173763298716371917497836182637287a19871213032106187b7949174978386738273817321737653637287a1918098302130321081732173807376537032))).map Grid.toRows)
private def box27686_18_gram704_run0 : Option (Grid 12) := box27686_18_gram704_run0Rows.map Grid.ofRows
private theorem box27686_18_gram704_run0_eq : (box27686_18_gram703_left.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b78686738173617321736372763254712130321063877194867391732173763298716371917497836182637287a19871213032106187b7949174978386738273817321737653637287a1918098302130321081732173807376537032)) = box27686_18_gram704_run0 := by decide +kernel

private def box27686_18_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram704_run0.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b7868673817361732173637276325471213032106387719486739173))).map Grid.toRows)
private def box27686_18_gram704_run32 : Option (Grid 12) := box27686_18_gram704_run32Rows.map Grid.ofRows
private theorem box27686_18_gram704_run32_eq : (box27686_18_gram704_run0.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b7868673817361732173637276325471213032106387719486739173)) = box27686_18_gram704_run32 := by decide +kernel

private def box27686_18_gram704_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram704_run32.bind (run row27686Orientation.signs 1 0x92b8))).map Grid.toRows)
private def box27686_18_gram704_run64 : Option (Grid 12) := box27686_18_gram704_run64Rows.map Grid.ofRows
private theorem box27686_18_gram704_run64_eq : (box27686_18_gram704_run32.bind (run row27686Orientation.signs 1 0x92b8)) = box27686_18_gram704_run64 := by decide +kernel

private theorem box27686_18_gram704_run : box27686_18_gram703_left.bind (run row27686Orientation.signs 65 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b78686738173617321736372763254712130321063877194867391732173763298716371917497836182637287a19871213032106187b7949174978386738273817321737653637287a1918098302130321081732173807376537032) = box27686_18_gram704_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b78686738173617321736372763254712130321063877194867391732173763298716371917497836182637287a19871213032106187b7949174978386738273817321737653637287a1918098302130321081732173807376537032 box27686_18_gram704_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b7868673817361732173637276325471213032106387719486739173 box27686_18_gram704_run32_eq (box27686_18_gram704_run64_eq))

def box27686_18_gram704 : Tree 12 := .close 65 0x92b898b692b682b6b286b27696749783867382736372763287a198716451321096b863876187b78686738173617321736372763254712130321063877194867391732173763298716371917497836182637287a19871213032106187b7949174978386738273817321737653637287a1918098302130321081732173807376537032
private theorem box27686_18_gram704_checked : box27686_18_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram704_run (by decide +kernel)

private def box27686_18_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram703_right.bind (run row27686Orientation.signs 32 0x9174978398719174978391739871917497839173987191749783917363729871321091749783917381737653637287a1987184a7917497839173817387a198719174978391809830213032108173217380737031))).map Grid.toRows)
private def box27686_18_gram705_run0 : Option (Grid 12) := box27686_18_gram705_run0Rows.map Grid.ofRows
private theorem box27686_18_gram705_run0_eq : (box27686_18_gram703_right.bind (run row27686Orientation.signs 32 0x9174978398719174978391739871917497839173987191749783917363729871321091749783917381737653637287a1987184a7917497839173817387a198719174978391809830213032108173217380737031)) = box27686_18_gram705_run0 := by decide +kernel

private def box27686_18_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram705_run0.bind (run row27686Orientation.signs 10 0x9174978398719174978391739871917497839173))).map Grid.toRows)
private def box27686_18_gram705_run32 : Option (Grid 12) := box27686_18_gram705_run32Rows.map Grid.ofRows
private theorem box27686_18_gram705_run32_eq : (box27686_18_gram705_run0.bind (run row27686Orientation.signs 10 0x9174978398719174978391739871917497839173)) = box27686_18_gram705_run32 := by decide +kernel

private theorem box27686_18_gram705_run : box27686_18_gram703_right.bind (run row27686Orientation.signs 42 0x9174978398719174978391739871917497839173987191749783917363729871321091749783917381737653637287a1987184a7917497839173817387a198719174978391809830213032108173217380737031) = box27686_18_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x9174978398719174978391739871917497839173987191749783917363729871321091749783917381737653637287a1987184a7917497839173817387a198719174978391809830213032108173217380737031 box27686_18_gram705_run0_eq (box27686_18_gram705_run32_eq)

private def box27686_18_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram705_run32 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram705_left : Option (Grid 12) := box27686_18_gram705_leftRows.map Grid.ofRows
private theorem box27686_18_gram705_left_eq : splitChild? row27686Orientation.signs box27686_18_gram705_run32 0 0 1 7 (-34816164198943) false = box27686_18_gram705_left := by decide +kernel

private def box27686_18_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram705_run32 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram705_right : Option (Grid 12) := box27686_18_gram705_rightRows.map Grid.ofRows
private theorem box27686_18_gram705_right_eq : splitChild? row27686Orientation.signs box27686_18_gram705_run32 0 0 1 7 (-34816164198943) true = box27686_18_gram705_right := by decide +kernel

private def box27686_18_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram705_left.bind (run row27686Orientation.signs 20 0x7194978484939183817387a198718471437143877194917497839173817387a184a19871a4718490))).map Grid.toRows)
private def box27686_18_gram706_run0 : Option (Grid 12) := box27686_18_gram706_run0Rows.map Grid.ofRows
private theorem box27686_18_gram706_run0_eq : (box27686_18_gram705_left.bind (run row27686Orientation.signs 20 0x7194978484939183817387a198718471437143877194917497839173817387a184a19871a4718490)) = box27686_18_gram706_run0 := by decide +kernel

private theorem box27686_18_gram706_run : box27686_18_gram705_left.bind (run row27686Orientation.signs 20 0x7194978484939183817387a198718471437143877194917497839173817387a184a19871a4718490) = box27686_18_gram706_run0 :=
  box27686_18_gram706_run0_eq

def box27686_18_gram706 : Tree 12 := .close 20 0x7194978484939183817387a198718471437143877194917497839173817387a184a19871a4718490
private theorem box27686_18_gram706_checked : box27686_18_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram706_run (by decide +kernel)

private def box27686_18_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram705_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640213032106182637284a14081849098408640213032106187608764a5b794b1838273817321738073a6537653607287a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_18_gram707_run0 : Option (Grid 12) := box27686_18_gram707_run0Rows.map Grid.ofRows
private theorem box27686_18_gram707_run0_eq : (box27686_18_gram705_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640213032106182637284a14081849098408640213032106187608764a5b794b1838273817321738073a6537653607287a184a1a4715471a3715371407175417031)) = box27686_18_gram707_run0 := by decide +kernel

private def box27686_18_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram707_run0.bind (run row27686Orientation.signs 22 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640))).map Grid.toRows)
private def box27686_18_gram707_run32 : Option (Grid 12) := box27686_18_gram707_run32Rows.map Grid.ofRows
private theorem box27686_18_gram707_run32_eq : (box27686_18_gram707_run0.bind (run row27686Orientation.signs 22 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640)) = box27686_18_gram707_run32 := by decide +kernel

private theorem box27686_18_gram707_run : box27686_18_gram705_right.bind (run row27686Orientation.signs 54 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640213032106182637284a14081849098408640213032106187608764a5b794b1838273817321738073a6537653607287a184a1a4715471a3715371407175417031) = box27686_18_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640213032106182637284a14081849098408640213032106187608764a5b794b1838273817321738073a6537653607287a184a1a4715471a3715371407175417031 box27686_18_gram707_run0_eq (box27686_18_gram707_run32_eq)

def box27686_18_gram707 : Tree 12 := .close 54 0x32103287218782b6b27686736372763287a1b781213032106387b18481736372763287a16371849098408640213032106182637284a14081849098408640213032106187608764a5b794b1838273817321738073a6537653607287a184a1a4715471a3715371407175417031
private theorem box27686_18_gram707_checked : box27686_18_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram707_run (by decide +kernel)

def box27686_18_gram705 : Tree 12 := .split 42 0x9174978398719174978391739871917497839173987191749783917363729871321091749783917381737653637287a1987184a7917497839173817387a198719174978391809830213032108173217380737031 1 7 (-34816164198943) box27686_18_gram706 box27686_18_gram707
private theorem box27686_18_gram705_checked : box27686_18_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram703_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram705_run box27686_18_gram705_left_eq box27686_18_gram705_right_eq box27686_18_gram706_checked box27686_18_gram707_checked

def box27686_18_gram703 : Tree 12 := .split 11 0x21303210217387a16371213032108173217375a1a471 3 7 (52482361949914) box27686_18_gram704 box27686_18_gram705
private theorem box27686_18_gram703_checked : box27686_18_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram703_run box27686_18_gram703_left_eq box27686_18_gram703_right_eq box27686_18_gram704_checked box27686_18_gram705_checked

private def box27686_18_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram702_right.bind (run row27686Orientation.signs 5 0x321021303210217375a1))).map Grid.toRows)
private def box27686_18_gram708_run0 : Option (Grid 12) := box27686_18_gram708_run0Rows.map Grid.ofRows
private theorem box27686_18_gram708_run0_eq : (box27686_18_gram702_right.bind (run row27686Orientation.signs 5 0x321021303210217375a1)) = box27686_18_gram708_run0 := by decide +kernel

private theorem box27686_18_gram708_run : box27686_18_gram702_right.bind (run row27686Orientation.signs 5 0x321021303210217375a1) = box27686_18_gram708_run0 :=
  box27686_18_gram708_run0_eq

private def box27686_18_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram708_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram708_left : Option (Grid 12) := box27686_18_gram708_leftRows.map Grid.ofRows
private theorem box27686_18_gram708_left_eq : splitChild? row27686Orientation.signs box27686_18_gram708_run0 0 0 3 7 (52482361949914) false = box27686_18_gram708_left := by decide +kernel

private def box27686_18_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram708_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram708_right : Option (Grid 12) := box27686_18_gram708_rightRows.map Grid.ofRows
private theorem box27686_18_gram708_right_eq : splitChild? row27686Orientation.signs box27686_18_gram708_run0 0 0 3 7 (52482361949914) true = box27686_18_gram708_right := by decide +kernel

private def box27686_18_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram708_left.bind (run row27686Orientation.signs 31 0x9830213032108173217380736372703287a121303210765386726372213032108273817321737653637287a1213032108173217321303210217353717031))).map Grid.toRows)
private def box27686_18_gram709_run0 : Option (Grid 12) := box27686_18_gram709_run0Rows.map Grid.ofRows
private theorem box27686_18_gram709_run0_eq : (box27686_18_gram708_left.bind (run row27686Orientation.signs 31 0x9830213032108173217380736372703287a121303210765386726372213032108273817321737653637287a1213032108173217321303210217353717031)) = box27686_18_gram709_run0 := by decide +kernel

private theorem box27686_18_gram709_run : box27686_18_gram708_left.bind (run row27686Orientation.signs 31 0x9830213032108173217380736372703287a121303210765386726372213032108273817321737653637287a1213032108173217321303210217353717031) = box27686_18_gram709_run0 :=
  box27686_18_gram709_run0_eq

private def box27686_18_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram709_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram709_left : Option (Grid 12) := box27686_18_gram709_leftRows.map Grid.ofRows
private theorem box27686_18_gram709_left_eq : splitChild? row27686Orientation.signs box27686_18_gram709_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram709_left := by decide +kernel

private def box27686_18_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram709_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram709_right : Option (Grid 12) := box27686_18_gram709_rightRows.map Grid.ofRows
private theorem box27686_18_gram709_right_eq : splitChild? row27686Orientation.signs box27686_18_gram709_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram709_right := by decide +kernel

private def box27686_18_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram709_left.bind (run row27686Orientation.signs 32 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b996b8b398b794b18491748493b19397835273807387a198715471537143719731903186219180981043a791749783827381736173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram710_run0 : Option (Grid 12) := box27686_18_gram710_run0Rows.map Grid.ofRows
private theorem box27686_18_gram710_run0_eq : (box27686_18_gram709_left.bind (run row27686Orientation.signs 32 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b996b8b398b794b18491748493b19397835273807387a198715471537143719731903186219180981043a791749783827381736173807387a175a1a471a3717031)) = box27686_18_gram710_run0 := by decide +kernel

private def box27686_18_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram710_run0.bind (run row27686Orientation.signs 31 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b9))).map Grid.toRows)
private def box27686_18_gram710_run32 : Option (Grid 12) := box27686_18_gram710_run32Rows.map Grid.ofRows
private theorem box27686_18_gram710_run32_eq : (box27686_18_gram710_run0.bind (run row27686Orientation.signs 31 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b9)) = box27686_18_gram710_run32 := by decide +kernel

private theorem box27686_18_gram710_run : box27686_18_gram709_left.bind (run row27686Orientation.signs 63 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b996b8b398b794b18491748493b19397835273807387a198715471537143719731903186219180981043a791749783827381736173807387a175a1a471a3717031) = box27686_18_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b996b8b398b794b18491748493b19397835273807387a198715471537143719731903186219180981043a791749783827381736173807387a175a1a471a3717031 box27686_18_gram710_run0_eq (box27686_18_gram710_run32_eq)

def box27686_18_gram710 : Tree 12 := .close 63 0x8162615286b982b996b892b8b298b297618782b65286b2768193867385739273827352739173b763967263527632b78198719271534197319231918063b996b8b398b794b18491748493b19397835273807387a198715471537143719731903186219180981043a791749783827381736173807387a175a1a471a3717031
private theorem box27686_18_gram710_checked : box27686_18_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram710_run (by decide +kernel)

private def box27686_18_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram709_right.bind (run row27686Orientation.signs 32 0x826586738573527387637563526353626352763253212130638752868673857382736352763287a18571637132105273817321736182635287a15371862121303210827352738173217387a175a1))).map Grid.toRows)
private def box27686_18_gram711_run0 : Option (Grid 12) := box27686_18_gram711_run0Rows.map Grid.ofRows
private theorem box27686_18_gram711_run0_eq : (box27686_18_gram709_right.bind (run row27686Orientation.signs 32 0x826586738573527387637563526353626352763253212130638752868673857382736352763287a18571637132105273817321736182635287a15371862121303210827352738173217387a175a1)) = box27686_18_gram711_run0 := by decide +kernel

private def box27686_18_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram711_run0.bind (run row27686Orientation.signs 7 0x8265867385735273876375635263))).map Grid.toRows)
private def box27686_18_gram711_run32 : Option (Grid 12) := box27686_18_gram711_run32Rows.map Grid.ofRows
private theorem box27686_18_gram711_run32_eq : (box27686_18_gram711_run0.bind (run row27686Orientation.signs 7 0x8265867385735273876375635263)) = box27686_18_gram711_run32 := by decide +kernel

private theorem box27686_18_gram711_run : box27686_18_gram709_right.bind (run row27686Orientation.signs 39 0x826586738573527387637563526353626352763253212130638752868673857382736352763287a18571637132105273817321736182635287a15371862121303210827352738173217387a175a1) = box27686_18_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826586738573527387637563526353626352763253212130638752868673857382736352763287a18571637132105273817321736182635287a15371862121303210827352738173217387a175a1 box27686_18_gram711_run0_eq (box27686_18_gram711_run32_eq)

def box27686_18_gram711 : Tree 12 := .close 39 0x826586738573527387637563526353626352763253212130638752868673857382736352763287a18571637132105273817321736182635287a15371862121303210827352738173217387a175a1
private theorem box27686_18_gram711_checked : box27686_18_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram711_run (by decide +kernel)

def box27686_18_gram709 : Tree 12 := .split 31 0x9830213032108173217380736372703287a121303210765386726372213032108273817321737653637287a1213032108173217321303210217353717031 1 7 (-34816164198943) box27686_18_gram710 box27686_18_gram711
private theorem box27686_18_gram709_checked : box27686_18_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram709_run box27686_18_gram709_left_eq box27686_18_gram709_right_eq box27686_18_gram710_checked box27686_18_gram711_checked

private def box27686_18_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram708_right.bind (run row27686Orientation.signs 11 0x32109830213032108073637287a12130817321737031))).map Grid.toRows)
private def box27686_18_gram712_run0 : Option (Grid 12) := box27686_18_gram712_run0Rows.map Grid.ofRows
private theorem box27686_18_gram712_run0_eq : (box27686_18_gram708_right.bind (run row27686Orientation.signs 11 0x32109830213032108073637287a12130817321737031)) = box27686_18_gram712_run0 := by decide +kernel

private theorem box27686_18_gram712_run : box27686_18_gram708_right.bind (run row27686Orientation.signs 11 0x32109830213032108073637287a12130817321737031) = box27686_18_gram712_run0 :=
  box27686_18_gram712_run0_eq

private def box27686_18_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram712_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram712_left : Option (Grid 12) := box27686_18_gram712_leftRows.map Grid.ofRows
private theorem box27686_18_gram712_left_eq : splitChild? row27686Orientation.signs box27686_18_gram712_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram712_left := by decide +kernel

private def box27686_18_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram712_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram712_right : Option (Grid 12) := box27686_18_gram712_rightRows.map Grid.ofRows
private theorem box27686_18_gram712_right_eq : splitChild? row27686Orientation.signs box27686_18_gram712_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram712_right := by decide +kernel

private def box27686_18_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram712_left.bind (run row27686Orientation.signs 32 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794917481939783817321738073a653637287a184a1547153714031849091809810321084a743a7917497838173217380737653607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram713_run0 : Option (Grid 12) := box27686_18_gram713_run0Rows.map Grid.ofRows
private theorem box27686_18_gram713_run0_eq : (box27686_18_gram712_left.bind (run row27686Orientation.signs 32 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794917481939783817321738073a653637287a184a1547153714031849091809810321084a743a7917497838173217380737653607287a175a1a471a37143717031)) = box27686_18_gram713_run0 := by decide +kernel

private def box27686_18_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram713_run0.bind (run row27686Orientation.signs 32 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794))).map Grid.toRows)
private def box27686_18_gram713_run32 : Option (Grid 12) := box27686_18_gram713_run32Rows.map Grid.ofRows
private theorem box27686_18_gram713_run32_eq : (box27686_18_gram713_run0.bind (run row27686Orientation.signs 32 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794)) = box27686_18_gram713_run32 := by decide +kernel

private def box27686_18_gram713_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram713_run32.bind (run row27686Orientation.signs 23 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b781))).map Grid.toRows)
private def box27686_18_gram713_run64 : Option (Grid 12) := box27686_18_gram713_run64Rows.map Grid.ofRows
private theorem box27686_18_gram713_run64_eq : (box27686_18_gram713_run32.bind (run row27686Orientation.signs 23 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b781)) = box27686_18_gram713_run64 := by decide +kernel

private theorem box27686_18_gram713_run : box27686_18_gram712_left.bind (run row27686Orientation.signs 87 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794917481939783817321738073a653637287a184a1547153714031849091809810321084a743a7917497838173217380737653607287a175a1a471a37143717031) = box27686_18_gram713_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794917481939783817321738073a653637287a184a1547153714031849091809810321084a743a7917497838173217380737653607287a175a1a471a37143717031 box27686_18_gram713_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794 box27686_18_gram713_run32_eq (box27686_18_gram713_run64_eq))

def box27686_18_gram713 : Tree 12 := .close 87 0x21b8b298b198b197218782b67194917481939783918386739273827381732173b7636372763287a1b2a1ba81b78198719271874197318490321063b996b8b398b1987194b1849174b19381939783a2739273917381732173807387a1987197319031918086403210b39864a5b794917481939783817321738073a653637287a184a1547153714031849091809810321084a743a7917497838173217380737653607287a175a1a471a37143717031
private theorem box27686_18_gram713_checked : box27686_18_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram713_run (by decide +kernel)

private def box27686_18_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram712_right.bind (run row27686Orientation.signs 23 0x52732130321021303210213032102130321081738672637287a18571537121303210827381732173765375a15371))).map Grid.toRows)
private def box27686_18_gram714_run0 : Option (Grid 12) := box27686_18_gram714_run0Rows.map Grid.ofRows
private theorem box27686_18_gram714_run0_eq : (box27686_18_gram712_right.bind (run row27686Orientation.signs 23 0x52732130321021303210213032102130321081738672637287a18571537121303210827381732173765375a15371)) = box27686_18_gram714_run0 := by decide +kernel

private theorem box27686_18_gram714_run : box27686_18_gram712_right.bind (run row27686Orientation.signs 23 0x52732130321021303210213032102130321081738672637287a18571537121303210827381732173765375a15371) = box27686_18_gram714_run0 :=
  box27686_18_gram714_run0_eq

private def box27686_18_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram714_run0 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram714_left : Option (Grid 12) := box27686_18_gram714_leftRows.map Grid.ofRows
private theorem box27686_18_gram714_left_eq : splitChild? row27686Orientation.signs box27686_18_gram714_run0 0 0 1 10 (57813678873000) false = box27686_18_gram714_left := by decide +kernel

private def box27686_18_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram714_run0 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram714_right : Option (Grid 12) := box27686_18_gram714_rightRows.map Grid.ofRows
private theorem box27686_18_gram714_right_eq : splitChild? row27686Orientation.signs box27686_18_gram714_run0 0 0 1 10 (57813678873000) true = box27686_18_gram714_right := by decide +kernel

private def box27686_18_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram714_left.bind (run row27686Orientation.signs 16 0x73627651638761876175763287a163a886a5a685a653635285a175a152a1a371))).map Grid.toRows)
private def box27686_18_gram715_run0 : Option (Grid 12) := box27686_18_gram715_run0Rows.map Grid.ofRows
private theorem box27686_18_gram715_run0_eq : (box27686_18_gram714_left.bind (run row27686Orientation.signs 16 0x73627651638761876175763287a163a886a5a685a653635285a175a152a1a371)) = box27686_18_gram715_run0 := by decide +kernel

private theorem box27686_18_gram715_run : box27686_18_gram714_left.bind (run row27686Orientation.signs 16 0x73627651638761876175763287a163a886a5a685a653635285a175a152a1a371) = box27686_18_gram715_run0 :=
  box27686_18_gram715_run0_eq

def box27686_18_gram715 : Tree 12 := .close 16 0x73627651638761876175763287a163a886a5a685a653635285a175a152a1a371
private theorem box27686_18_gram715_checked : box27686_18_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram714_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram715_run (by decide +kernel)

private def box27686_18_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram714_right.bind (run row27686Orientation.signs 32 0x653253213210638752862186617582658673857382735273817361826352763287a185a1537163a886a5a68582658573827352738173a653635287a185a175a152a1a371a271))).map Grid.toRows)
private def box27686_18_gram716_run0 : Option (Grid 12) := box27686_18_gram716_run0Rows.map Grid.ofRows
private theorem box27686_18_gram716_run0_eq : (box27686_18_gram714_right.bind (run row27686Orientation.signs 32 0x653253213210638752862186617582658673857382735273817361826352763287a185a1537163a886a5a68582658573827352738173a653635287a185a175a152a1a371a271)) = box27686_18_gram716_run0 := by decide +kernel

private def box27686_18_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram716_run0.bind (run row27686Orientation.signs 3 0x653253213210))).map Grid.toRows)
private def box27686_18_gram716_run32 : Option (Grid 12) := box27686_18_gram716_run32Rows.map Grid.ofRows
private theorem box27686_18_gram716_run32_eq : (box27686_18_gram716_run0.bind (run row27686Orientation.signs 3 0x653253213210)) = box27686_18_gram716_run32 := by decide +kernel

private theorem box27686_18_gram716_run : box27686_18_gram714_right.bind (run row27686Orientation.signs 35 0x653253213210638752862186617582658673857382735273817361826352763287a185a1537163a886a5a68582658573827352738173a653635287a185a175a152a1a371a271) = box27686_18_gram716_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x653253213210638752862186617582658673857382735273817361826352763287a185a1537163a886a5a68582658573827352738173a653635287a185a175a152a1a371a271 box27686_18_gram716_run0_eq (box27686_18_gram716_run32_eq)

def box27686_18_gram716 : Tree 12 := .close 35 0x653253213210638752862186617582658673857382735273817361826352763287a185a1537163a886a5a68582658573827352738173a653635287a185a175a152a1a371a271
private theorem box27686_18_gram716_checked : box27686_18_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram714_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram716_run (by decide +kernel)

def box27686_18_gram714 : Tree 12 := .split 23 0x52732130321021303210213032102130321081738672637287a18571537121303210827381732173765375a15371 1 10 (57813678873000) box27686_18_gram715 box27686_18_gram716
private theorem box27686_18_gram714_checked : box27686_18_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram712_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram714_run box27686_18_gram714_left_eq box27686_18_gram714_right_eq box27686_18_gram715_checked box27686_18_gram716_checked

def box27686_18_gram712 : Tree 12 := .split 11 0x32109830213032108073637287a12130817321737031 1 7 (-34816164198943) box27686_18_gram713 box27686_18_gram714
private theorem box27686_18_gram712_checked : box27686_18_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram708_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram712_run box27686_18_gram712_left_eq box27686_18_gram712_right_eq box27686_18_gram713_checked box27686_18_gram714_checked

def box27686_18_gram708 : Tree 12 := .split 5 0x321021303210217375a1 3 7 (52482361949914) box27686_18_gram709 box27686_18_gram712
private theorem box27686_18_gram708_checked : box27686_18_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram708_run box27686_18_gram708_left_eq box27686_18_gram708_right_eq box27686_18_gram709_checked box27686_18_gram712_checked

def box27686_18_gram702 : Tree 12 := .split 4 0x9230321021733210 1 10 (46314921535971) box27686_18_gram703 box27686_18_gram708
private theorem box27686_18_gram702_checked : box27686_18_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram702_run box27686_18_gram702_left_eq box27686_18_gram702_right_eq box27686_18_gram703_checked box27686_18_gram708_checked

def box27686_18_gram700 : Tree 12 := .split 3 0x817387a12130 1 7 (-46314921535972) box27686_18_gram701 box27686_18_gram702
theorem box27686_18_gram700_checked : box27686_18_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram700_run box27686_18_gram700_left_eq box27686_18_gram700_right_eq box27686_18_gram701_checked box27686_18_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
