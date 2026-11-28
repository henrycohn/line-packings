module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram685_left.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_16_gram686_run0 : Option (Grid 12) := box27686_16_gram686_run0Rows.map Grid.ofRows
private theorem box27686_16_gram686_run0_eq : (box27686_16_gram685_left.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_16_gram686_run0 := by decide +kernel

private theorem box27686_16_gram686_run : box27686_16_gram685_left.bind (run row27686Orientation.signs 2 0x43717031) = box27686_16_gram686_run0 :=
  box27686_16_gram686_run0_eq

private def box27686_16_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram686_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram686_left : Option (Grid 12) := box27686_16_gram686_leftRows.map Grid.ofRows
private theorem box27686_16_gram686_left_eq : splitChild? row27686Orientation.signs box27686_16_gram686_run0 0 0 1 10 (91492429629098) false = box27686_16_gram686_left := by decide +kernel

private def box27686_16_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram686_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram686_right : Option (Grid 12) := box27686_16_gram686_rightRows.map Grid.ofRows
private theorem box27686_16_gram686_right_eq : splitChild? row27686Orientation.signs box27686_16_gram686_run0 0 0 1 10 (91492429629098) true = box27686_16_gram686_right := by decide +kernel

private def box27686_16_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram686_left.bind (run row27686Orientation.signs 32 0x917481939783917387a198109174819397839173807387a181939783917387a18193981091749783807387a181939173981091749783439198109174978391809810917497839840849098408493983084a743a7807387a1a471a371))).map Grid.toRows)
private def box27686_16_gram687_run0 : Option (Grid 12) := box27686_16_gram687_run0Rows.map Grid.ofRows
private theorem box27686_16_gram687_run0_eq : (box27686_16_gram686_left.bind (run row27686Orientation.signs 32 0x917481939783917387a198109174819397839173807387a181939783917387a18193981091749783807387a181939173981091749783439198109174978391809810917497839840849098408493983084a743a7807387a1a471a371)) = box27686_16_gram687_run0 := by decide +kernel

private def box27686_16_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram687_run0.bind (run row27686Orientation.signs 14 0x917481939783917387a198109174819397839173807387a181939783))).map Grid.toRows)
private def box27686_16_gram687_run32 : Option (Grid 12) := box27686_16_gram687_run32Rows.map Grid.ofRows
private theorem box27686_16_gram687_run32_eq : (box27686_16_gram687_run0.bind (run row27686Orientation.signs 14 0x917481939783917387a198109174819397839173807387a181939783)) = box27686_16_gram687_run32 := by decide +kernel

private theorem box27686_16_gram687_run : box27686_16_gram686_left.bind (run row27686Orientation.signs 46 0x917481939783917387a198109174819397839173807387a181939783917387a18193981091749783807387a181939173981091749783439198109174978391809810917497839840849098408493983084a743a7807387a1a471a371) = box27686_16_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x917481939783917387a198109174819397839173807387a181939783917387a18193981091749783807387a181939173981091749783439198109174978391809810917497839840849098408493983084a743a7807387a1a471a371 box27686_16_gram687_run0_eq (box27686_16_gram687_run32_eq)

private def box27686_16_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram687_run32 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram687_left : Option (Grid 12) := box27686_16_gram687_leftRows.map Grid.ofRows
private theorem box27686_16_gram687_left_eq : splitChild? row27686Orientation.signs box27686_16_gram687_run32 0 0 3 7 (51741067376034) false = box27686_16_gram687_left := by decide +kernel

private def box27686_16_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram687_run32 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram687_right : Option (Grid 12) := box27686_16_gram687_rightRows.map Grid.ofRows
private theorem box27686_16_gram687_right_eq : splitChild? row27686Orientation.signs box27686_16_gram687_run32 0 0 3 7 (51741067376034) true = box27686_16_gram687_right := by decide +kernel

private def box27686_16_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram687_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810b398b19871947094b1849174b1938193b783978391732173807387a175a190314031849032709810b3989174819397839173807387a180914371903170319810))).map Grid.toRows)
private def box27686_16_gram688_run0 : Option (Grid 12) := box27686_16_gram688_run0Rows.map Grid.ofRows
private theorem box27686_16_gram688_run0_eq : (box27686_16_gram687_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810b398b19871947094b1849174b1938193b783978391732173807387a175a190314031849032709810b3989174819397839173807387a180914371903170319810)) = box27686_16_gram688_run0 := by decide +kernel

private def box27686_16_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram688_run0.bind (run row27686Orientation.signs 21 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810))).map Grid.toRows)
private def box27686_16_gram688_run32 : Option (Grid 12) := box27686_16_gram688_run32Rows.map Grid.ofRows
private theorem box27686_16_gram688_run32_eq : (box27686_16_gram688_run0.bind (run row27686Orientation.signs 21 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810)) = box27686_16_gram688_run32 := by decide +kernel

private theorem box27686_16_gram688_run : box27686_16_gram687_left.bind (run row27686Orientation.signs 53 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810b398b19871947094b1849174b1938193b783978391732173807387a175a190314031849032709810b3989174819397839173807387a180914371903170319810) = box27686_16_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810b398b19871947094b1849174b1938193b783978391732173807387a175a190314031849032709810b3989174819397839173807387a180914371903170319810 box27686_16_gram688_run0_eq (box27686_16_gram688_run32_eq)

def box27686_16_gram688 : Tree 12 := .close 53 0x52b6b265b284b573b2738273527387a175a18791b781b481847153718741973142318490327021309810b398b19871947094b1849174b1938193b783978391732173807387a175a190314031849032709810b3989174819397839173807387a180914371903170319810
private theorem box27686_16_gram688_checked : box27686_16_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram687_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram688_run (by decide +kernel)

private def box27686_16_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram687_right.bind (run row27686Orientation.signs 19 0x9187719491748193978398739173817387a18791973171949174819397839873917387a19731))).map Grid.toRows)
private def box27686_16_gram689_run0 : Option (Grid 12) := box27686_16_gram689_run0Rows.map Grid.ofRows
private theorem box27686_16_gram689_run0_eq : (box27686_16_gram687_right.bind (run row27686Orientation.signs 19 0x9187719491748193978398739173817387a18791973171949174819397839873917387a19731)) = box27686_16_gram689_run0 := by decide +kernel

private theorem box27686_16_gram689_run : box27686_16_gram687_right.bind (run row27686Orientation.signs 19 0x9187719491748193978398739173817387a18791973171949174819397839873917387a19731) = box27686_16_gram689_run0 :=
  box27686_16_gram689_run0_eq

def box27686_16_gram689 : Tree 12 := .close 19 0x9187719491748193978398739173817387a18791973171949174819397839873917387a19731
private theorem box27686_16_gram689_checked : box27686_16_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram687_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram689_run (by decide +kernel)

def box27686_16_gram687 : Tree 12 := .split 46 0x917481939783917387a198109174819397839173807387a181939783917387a18193981091749783807387a181939173981091749783439198109174978391809810917497839840849098408493983084a743a7807387a1a471a371 3 7 (51741067376034) box27686_16_gram688 box27686_16_gram689
private theorem box27686_16_gram687_checked : box27686_16_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram686_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram687_run box27686_16_gram687_left_eq box27686_16_gram687_right_eq box27686_16_gram688_checked box27686_16_gram689_checked

private def box27686_16_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram686_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_16_gram690_run0 : Option (Grid 12) := box27686_16_gram690_run0Rows.map Grid.ofRows
private theorem box27686_16_gram690_run0_eq : (box27686_16_gram686_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_16_gram690_run0 := by decide +kernel

private theorem box27686_16_gram690_run : box27686_16_gram686_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_16_gram690_run0 :=
  box27686_16_gram690_run0_eq

private def box27686_16_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram690_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram690_left : Option (Grid 12) := box27686_16_gram690_leftRows.map Grid.ofRows
private theorem box27686_16_gram690_left_eq : splitChild? row27686Orientation.signs box27686_16_gram690_run0 0 0 3 7 (51741067376034) false = box27686_16_gram690_left := by decide +kernel

private def box27686_16_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram690_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram690_right : Option (Grid 12) := box27686_16_gram690_rightRows.map Grid.ofRows
private theorem box27686_16_gram690_right_eq : splitChild? row27686Orientation.signs box27686_16_gram690_run0 0 0 3 7 (51741067376034) true = box27686_16_gram690_right := by decide +kernel

private def box27686_16_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram690_left.bind (run row27686Orientation.signs 10 0x8493984084938473807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_16_gram691_run0 : Option (Grid 12) := box27686_16_gram691_run0Rows.map Grid.ofRows
private theorem box27686_16_gram691_run0_eq : (box27686_16_gram690_left.bind (run row27686Orientation.signs 10 0x8493984084938473807387a1403187a3a3714371)) = box27686_16_gram691_run0 := by decide +kernel

private theorem box27686_16_gram691_run : box27686_16_gram690_left.bind (run row27686Orientation.signs 10 0x8493984084938473807387a1403187a3a3714371) = box27686_16_gram691_run0 :=
  box27686_16_gram691_run0_eq

private def box27686_16_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram691_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram691_left : Option (Grid 12) := box27686_16_gram691_leftRows.map Grid.ofRows
private theorem box27686_16_gram691_left_eq : splitChild? row27686Orientation.signs box27686_16_gram691_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram691_left := by decide +kernel

private def box27686_16_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram691_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram691_right : Option (Grid 12) := box27686_16_gram691_rightRows.map Grid.ofRows
private theorem box27686_16_gram691_right_eq : splitChild? row27686Orientation.signs box27686_16_gram691_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram691_right := by decide +kernel

private def box27686_16_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram691_left.bind (run row27686Orientation.signs 32 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783807387a1847187419031984091409174849397838173217387a1847153718741403184a03270981084938173a0738073914387a175a1a471a371437170319840))).map Grid.toRows)
private def box27686_16_gram692_run0 : Option (Grid 12) := box27686_16_gram692_run0Rows.map Grid.ofRows
private theorem box27686_16_gram692_run0_eq : (box27686_16_gram691_left.bind (run row27686Orientation.signs 32 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783807387a1847187419031984091409174849397838173217387a1847153718741403184a03270981084938173a0738073914387a175a1a471a371437170319840)) = box27686_16_gram692_run0 := by decide +kernel

private def box27686_16_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram692_run0.bind (run row27686Orientation.signs 32 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783))).map Grid.toRows)
private def box27686_16_gram692_run32 : Option (Grid 12) := box27686_16_gram692_run32Rows.map Grid.ofRows
private theorem box27686_16_gram692_run32_eq : (box27686_16_gram692_run0.bind (run row27686Orientation.signs 32 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783)) = box27686_16_gram692_run32 := by decide +kernel

private def box27686_16_gram692_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram692_run32.bind (run row27686Orientation.signs 17 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573))).map Grid.toRows)
private def box27686_16_gram692_run64 : Option (Grid 12) := box27686_16_gram692_run64Rows.map Grid.ofRows
private theorem box27686_16_gram692_run64_eq : (box27686_16_gram692_run32.bind (run row27686Orientation.signs 17 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573)) = box27686_16_gram692_run64 := by decide +kernel

private theorem box27686_16_gram692_run : box27686_16_gram691_left.bind (run row27686Orientation.signs 81 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783807387a1847187419031984091409174849397838173217387a1847153718741403184a03270981084938173a0738073914387a175a1a471a371437170319840) = box27686_16_gram692_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783807387a1847187419031984091409174849397838173217387a1847153718741403184a03270981084938173a0738073914387a175a1a471a371437170319840 box27686_16_gram692_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783 box27686_16_gram692_run32_eq (box27686_16_gram692_run64_eq))

def box27686_16_gram692 : Tree 12 := .close 81 0xb1626152b28121a0b198a098a08752b6b265b184a974917481939783a0839873b573b273a273827352739173807387a18091b781a4818741973190313270b398b19884a7a487b79470949174b1939783817387a187419840b398b184917481939783807387a1847187419031984091409174849397838173217387a1847153718741403184a03270981084938173a0738073914387a175a1a471a371437170319840
private theorem box27686_16_gram692_checked : box27686_16_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram691_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram692_run (by decide +kernel)

private def box27686_16_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram691_right.bind (run row27686Orientation.signs 32 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653635287a184718741973190313210917484939783847352738173217387a1984091403210847381732173637287a1537140313270817387a175a1a37143717031))).map Grid.toRows)
private def box27686_16_gram693_run0 : Option (Grid 12) := box27686_16_gram693_run0Rows.map Grid.ofRows
private theorem box27686_16_gram693_run0_eq : (box27686_16_gram691_right.bind (run row27686Orientation.signs 32 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653635287a184718741973190313210917484939783847352738173217387a1984091403210847381732173637287a1537140313270817387a175a1a37143717031)) = box27686_16_gram693_run0 := by decide +kernel

private def box27686_16_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram693_run0.bind (run row27686Orientation.signs 32 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653))).map Grid.toRows)
private def box27686_16_gram693_run32 : Option (Grid 12) := box27686_16_gram693_run32Rows.map Grid.ofRows
private theorem box27686_16_gram693_run32_eq : (box27686_16_gram693_run0.bind (run row27686Orientation.signs 32 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653)) = box27686_16_gram693_run32 := by decide +kernel

private def box27686_16_gram693_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram693_run32.bind (run row27686Orientation.signs 3 0x769196719761))).map Grid.toRows)
private def box27686_16_gram693_run64 : Option (Grid 12) := box27686_16_gram693_run64Rows.map Grid.ofRows
private theorem box27686_16_gram693_run64_eq : (box27686_16_gram693_run32.bind (run row27686Orientation.signs 3 0x769196719761)) = box27686_16_gram693_run64 := by decide +kernel

private theorem box27686_16_gram693_run : box27686_16_gram691_right.bind (run row27686Orientation.signs 67 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653635287a184718741973190313210917484939783847352738173217387a1984091403210847381732173637287a1537140313270817387a175a1a37143717031) = box27686_16_gram693_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653635287a184718741973190313210917484939783847352738173217387a1984091403210847381732173637287a1537140313270817387a175a1a37143717031 box27686_16_gram693_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653 box27686_16_gram693_run32_eq (box27686_16_gram693_run64_eq))

def box27686_16_gram693 : Tree 12 := .close 67 0x769196719761973196b8619761759174978386736352763287a19840321063b996b8b39881932173807387a18471874186219840321061a582735273817321738073a6537653635287a184718741973190313210917484939783847352738173217387a1984091403210847381732173637287a1537140313270817387a175a1a37143717031
private theorem box27686_16_gram693_checked : box27686_16_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram691_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram693_run (by decide +kernel)

def box27686_16_gram691 : Tree 12 := .split 10 0x8493984084938473807387a1403187a3a3714371 1 7 (-56861732013596) box27686_16_gram692 box27686_16_gram693
private theorem box27686_16_gram691_checked : box27686_16_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram691_run box27686_16_gram691_left_eq box27686_16_gram691_right_eq box27686_16_gram692_checked box27686_16_gram693_checked

private def box27686_16_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram690_right.bind (run row27686Orientation.signs 10 0x9840849398308473807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_16_gram694_run0 : Option (Grid 12) := box27686_16_gram694_run0Rows.map Grid.ofRows
private theorem box27686_16_gram694_run0_eq : (box27686_16_gram690_right.bind (run row27686Orientation.signs 10 0x9840849398308473807387a1403187a3a3714371)) = box27686_16_gram694_run0 := by decide +kernel

private theorem box27686_16_gram694_run : box27686_16_gram690_right.bind (run row27686Orientation.signs 10 0x9840849398308473807387a1403187a3a3714371) = box27686_16_gram694_run0 :=
  box27686_16_gram694_run0_eq

private def box27686_16_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram694_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram694_left : Option (Grid 12) := box27686_16_gram694_leftRows.map Grid.ofRows
private theorem box27686_16_gram694_left_eq : splitChild? row27686Orientation.signs box27686_16_gram694_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram694_left := by decide +kernel

private def box27686_16_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram694_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram694_right : Option (Grid 12) := box27686_16_gram694_rightRows.map Grid.ofRows
private theorem box27686_16_gram694_right_eq : splitChild? row27686Orientation.signs box27686_16_gram694_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram694_right := by decide +kernel

private def box27686_16_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram694_left.bind (run row27686Orientation.signs 32 0x87a18791973181909180981091749783807387a187419031917481939783917387a19840917484938193978398438471874184a098108493a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_16_gram695_run0 : Option (Grid 12) := box27686_16_gram695_run0Rows.map Grid.ofRows
private theorem box27686_16_gram695_run0_eq : (box27686_16_gram694_left.bind (run row27686Orientation.signs 32 0x87a18791973181909180981091749783807387a187419031917481939783917387a19840917484938193978398438471874184a098108493a0738073914387a1a47143717031)) = box27686_16_gram695_run0 := by decide +kernel

private def box27686_16_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram695_run0.bind (run row27686Orientation.signs 3 0x87a187919731))).map Grid.toRows)
private def box27686_16_gram695_run32 : Option (Grid 12) := box27686_16_gram695_run32Rows.map Grid.ofRows
private theorem box27686_16_gram695_run32_eq : (box27686_16_gram695_run0.bind (run row27686Orientation.signs 3 0x87a187919731)) = box27686_16_gram695_run32 := by decide +kernel

private theorem box27686_16_gram695_run : box27686_16_gram694_left.bind (run row27686Orientation.signs 35 0x87a18791973181909180981091749783807387a187419031917481939783917387a19840917484938193978398438471874184a098108493a0738073914387a1a47143717031) = box27686_16_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a18791973181909180981091749783807387a187419031917481939783917387a19840917484938193978398438471874184a098108493a0738073914387a1a47143717031 box27686_16_gram695_run0_eq (box27686_16_gram695_run32_eq)

def box27686_16_gram695 : Tree 12 := .close 35 0x87a18791973181909180981091749783807387a187419031917481939783917387a19840917484938193978398438471874184a098108493a0738073914387a1a47143717031
private theorem box27686_16_gram695_checked : box27686_16_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram695_run (by decide +kernel)

private def box27686_16_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram694_right.bind (run row27686Orientation.signs 32 0x819398408073874184a0807387a187418193984084a08073637287a187418193984084a0914084932173807387a15371403132709840849384738173a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram696_run0 : Option (Grid 12) := box27686_16_gram696_run0Rows.map Grid.ofRows
private theorem box27686_16_gram696_run0_eq : (box27686_16_gram694_right.bind (run row27686Orientation.signs 32 0x819398408073874184a0807387a187418193984084a08073637287a187418193984084a0914084932173807387a15371403132709840849384738173a0738073914387a175a1a471a37143717031)) = box27686_16_gram696_run0 := by decide +kernel

private def box27686_16_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram696_run0.bind (run row27686Orientation.signs 7 0x819398408073874184a0807387a1))).map Grid.toRows)
private def box27686_16_gram696_run32 : Option (Grid 12) := box27686_16_gram696_run32Rows.map Grid.ofRows
private theorem box27686_16_gram696_run32_eq : (box27686_16_gram696_run0.bind (run row27686Orientation.signs 7 0x819398408073874184a0807387a1)) = box27686_16_gram696_run32 := by decide +kernel

private theorem box27686_16_gram696_run : box27686_16_gram694_right.bind (run row27686Orientation.signs 39 0x819398408073874184a0807387a187418193984084a08073637287a187418193984084a0914084932173807387a15371403132709840849384738173a0738073914387a175a1a471a37143717031) = box27686_16_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x819398408073874184a0807387a187418193984084a08073637287a187418193984084a0914084932173807387a15371403132709840849384738173a0738073914387a175a1a471a37143717031 box27686_16_gram696_run0_eq (box27686_16_gram696_run32_eq)

private def box27686_16_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram696_run32 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram696_left : Option (Grid 12) := box27686_16_gram696_leftRows.map Grid.ofRows
private theorem box27686_16_gram696_left_eq : splitChild? row27686Orientation.signs box27686_16_gram696_run32 0 0 1 10 (103035995500932) false = box27686_16_gram696_left := by decide +kernel

private def box27686_16_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram696_run32 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram696_right : Option (Grid 12) := box27686_16_gram696_rightRows.map Grid.ofRows
private theorem box27686_16_gram696_right_eq : splitChild? row27686Orientation.signs box27686_16_gram696_run32 0 0 1 10 (103035995500932) true = box27686_16_gram696_right := by decide +kernel

private def box27686_16_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram696_left.bind (run row27686Orientation.signs 32 0x917676a561a5a695a6856175a97491749783a6739573763287a1973163b996b8b39886a5957491748193978385739173a6537653635287a15371874198408193a983978352738073984387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram697_run0 : Option (Grid 12) := box27686_16_gram697_run0Rows.map Grid.ofRows
private theorem box27686_16_gram697_run0_eq : (box27686_16_gram696_left.bind (run row27686Orientation.signs 32 0x917676a561a5a695a6856175a97491749783a6739573763287a1973163b996b8b39886a5957491748193978385739173a6537653635287a15371874198408193a983978352738073984387a175a184a154a1a471a371)) = box27686_16_gram697_run0 := by decide +kernel

private def box27686_16_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram697_run0.bind (run row27686Orientation.signs 11 0x917676a561a5a695a6856175a97491749783a6739573))).map Grid.toRows)
private def box27686_16_gram697_run32 : Option (Grid 12) := box27686_16_gram697_run32Rows.map Grid.ofRows
private theorem box27686_16_gram697_run32_eq : (box27686_16_gram697_run0.bind (run row27686Orientation.signs 11 0x917676a561a5a695a6856175a97491749783a6739573)) = box27686_16_gram697_run32 := by decide +kernel

private theorem box27686_16_gram697_run : box27686_16_gram696_left.bind (run row27686Orientation.signs 43 0x917676a561a5a695a6856175a97491749783a6739573763287a1973163b996b8b39886a5957491748193978385739173a6537653635287a15371874198408193a983978352738073984387a175a184a154a1a471a371) = box27686_16_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x917676a561a5a695a6856175a97491749783a6739573763287a1973163b996b8b39886a5957491748193978385739173a6537653635287a15371874198408193a983978352738073984387a175a184a154a1a471a371 box27686_16_gram697_run0_eq (box27686_16_gram697_run32_eq)

def box27686_16_gram697 : Tree 12 := .close 43 0x917676a561a5a695a6856175a97491749783a6739573763287a1973163b996b8b39886a5957491748193978385739173a6537653635287a15371874198408193a983978352738073984387a175a184a154a1a471a371
private theorem box27686_16_gram697_checked : box27686_16_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram697_run (by decide +kernel)

private def box27686_16_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram696_right.bind (run row27686Orientation.signs 32 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731a6218621984061a59174819397838273527391738073a6537653635287a18471547153718741984091748193a9839783a2735273984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_16_gram698_run0 : Option (Grid 12) := box27686_16_gram698_run0Rows.map Grid.ofRows
private theorem box27686_16_gram698_run0_eq : (box27686_16_gram696_right.bind (run row27686Orientation.signs 32 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731a6218621984061a59174819397838273527391738073a6537653635287a18471547153718741984091748193a9839783a2735273984387a175a184a1a471a371)) = box27686_16_gram698_run0 := by decide +kernel

private def box27686_16_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram698_run0.bind (run row27686Orientation.signs 32 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731))).map Grid.toRows)
private def box27686_16_gram698_run32 : Option (Grid 12) := box27686_16_gram698_run32Rows.map Grid.ofRows
private theorem box27686_16_gram698_run32_eq : (box27686_16_gram698_run0.bind (run row27686Orientation.signs 32 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731)) = box27686_16_gram698_run32 := by decide +kernel

private def box27686_16_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram698_run32.bind (run row27686Orientation.signs 3 0x865486936493))).map Grid.toRows)
private def box27686_16_gram698_run64 : Option (Grid 12) := box27686_16_gram698_run64Rows.map Grid.ofRows
private theorem box27686_16_gram698_run64_eq : (box27686_16_gram698_run32.bind (run row27686Orientation.signs 3 0x865486936493)) = box27686_16_gram698_run64 := by decide +kernel

private theorem box27686_16_gram698_run : box27686_16_gram696_right.bind (run row27686Orientation.signs 67 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731a6218621984061a59174819397838273527391738073a6537653635287a18471547153718741984091748193a9839783a2735273984387a175a184a1a471a371) = box27686_16_gram698_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731a6218621984061a59174819397838273527391738073a6537653635287a18471547153718741984091748193a9839783a2735273984387a175a184a1a471a371 box27686_16_gram698_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731 box27686_16_gram698_run32_eq (box27686_16_gram698_run64_eq))

def box27686_16_gram698 : Tree 12 := .close 67 0x8654869364939683645363728562763264a176819671857184718261862186b963b961a996b8b39864a561a5a685a97491748193978385738273917387a19671857187419731a6218621984061a59174819397838273527391738073a6537653635287a18471547153718741984091748193a9839783a2735273984387a175a184a1a471a371
private theorem box27686_16_gram698_checked : box27686_16_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram698_run (by decide +kernel)

def box27686_16_gram696 : Tree 12 := .split 39 0x819398408073874184a0807387a187418193984084a08073637287a187418193984084a0914084932173807387a15371403132709840849384738173a0738073914387a175a1a471a37143717031 1 10 (103035995500932) box27686_16_gram697 box27686_16_gram698
private theorem box27686_16_gram696_checked : box27686_16_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram696_run box27686_16_gram696_left_eq box27686_16_gram696_right_eq box27686_16_gram697_checked box27686_16_gram698_checked

def box27686_16_gram694 : Tree 12 := .split 10 0x9840849398308473807387a1403187a3a3714371 1 7 (-56861732013596) box27686_16_gram695 box27686_16_gram696
private theorem box27686_16_gram694_checked : box27686_16_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram694_run box27686_16_gram694_left_eq box27686_16_gram694_right_eq box27686_16_gram695_checked box27686_16_gram696_checked

def box27686_16_gram690 : Tree 12 := .split 3 0x43a7a471a371 3 7 (51741067376034) box27686_16_gram691 box27686_16_gram694
private theorem box27686_16_gram690_checked : box27686_16_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram686_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram690_run box27686_16_gram690_left_eq box27686_16_gram690_right_eq box27686_16_gram691_checked box27686_16_gram694_checked

def box27686_16_gram686 : Tree 12 := .split 2 0x43717031 1 10 (91492429629098) box27686_16_gram687 box27686_16_gram690
theorem box27686_16_gram686_checked : box27686_16_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram685_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram686_run box27686_16_gram686_left_eq box27686_16_gram686_right_eq box27686_16_gram687_checked box27686_16_gram690_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
