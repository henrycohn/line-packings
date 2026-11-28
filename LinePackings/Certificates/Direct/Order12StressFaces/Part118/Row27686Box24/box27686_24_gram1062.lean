module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1058_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_24_gram1062_run0 : Option (Grid 12) := box27686_24_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1062_run0_eq : (box27686_24_gram1058_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_24_gram1062_run0 := by decide +kernel

private theorem box27686_24_gram1062_run : box27686_24_gram1058_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_24_gram1062_run0 :=
  box27686_24_gram1062_run0_eq

private def box27686_24_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1062_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram1062_left : Option (Grid 12) := box27686_24_gram1062_leftRows.map Grid.ofRows
private theorem box27686_24_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1062_run0 0 0 3 7 (54727129396237) false = box27686_24_gram1062_left := by decide +kernel

private def box27686_24_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1062_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram1062_right : Option (Grid 12) := box27686_24_gram1062_rightRows.map Grid.ofRows
private theorem box27686_24_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1062_run0 0 0 3 7 (54727129396237) true = box27686_24_gram1062_right := by decide +kernel

private def box27686_24_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1062_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371))).map Grid.toRows)
private def box27686_24_gram1063_run0 : Option (Grid 12) := box27686_24_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1063_run0_eq : (box27686_24_gram1062_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371)) = box27686_24_gram1063_run0 := by decide +kernel

private theorem box27686_24_gram1063_run : box27686_24_gram1062_left.bind (run row27686Orientation.signs 4 0x403187a3a3714371) = box27686_24_gram1063_run0 :=
  box27686_24_gram1063_run0_eq

private def box27686_24_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1063_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1063_left : Option (Grid 12) := box27686_24_gram1063_leftRows.map Grid.ofRows
private theorem box27686_24_gram1063_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1063_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1063_left := by decide +kernel

private def box27686_24_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1063_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1063_right : Option (Grid 12) := box27686_24_gram1063_rightRows.map Grid.ofRows
private theorem box27686_24_gram1063_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1063_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1063_right := by decide +kernel

private def box27686_24_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1063_left.bind (run row27686Orientation.signs 29 0x917497839173817387a19840978384738173807387a19840849384738173807387a198408493817387a19840849384738173807387a1817387a1))).map Grid.toRows)
private def box27686_24_gram1064_run0 : Option (Grid 12) := box27686_24_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1064_run0_eq : (box27686_24_gram1063_left.bind (run row27686Orientation.signs 29 0x917497839173817387a19840978384738173807387a19840849384738173807387a198408493817387a19840849384738173807387a1817387a1)) = box27686_24_gram1064_run0 := by decide +kernel

private theorem box27686_24_gram1064_run : box27686_24_gram1063_left.bind (run row27686Orientation.signs 29 0x917497839173817387a19840978384738173807387a19840849384738173807387a198408493817387a19840849384738173807387a1817387a1) = box27686_24_gram1064_run0 :=
  box27686_24_gram1064_run0_eq

private def box27686_24_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1064_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1064_left : Option (Grid 12) := box27686_24_gram1064_leftRows.map Grid.ofRows
private theorem box27686_24_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1064_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1064_left := by decide +kernel

private def box27686_24_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1064_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1064_right : Option (Grid 12) := box27686_24_gram1064_rightRows.map Grid.ofRows
private theorem box27686_24_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1064_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1064_right := by decide +kernel

private def box27686_24_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1064_left.bind (run row27686Orientation.signs 32 0xa841849081909810a48791749783807387a184a18091874190319174819397839873917387a184718741973140319174849397838473817387a19871a471437197317031))).map Grid.toRows)
private def box27686_24_gram1065_run0 : Option (Grid 12) := box27686_24_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1065_run0_eq : (box27686_24_gram1064_left.bind (run row27686Orientation.signs 32 0xa841849081909810a48791749783807387a184a18091874190319174819397839873917387a184718741973140319174849397838473817387a19871a471437197317031)) = box27686_24_gram1065_run0 := by decide +kernel

private def box27686_24_gram1065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1065_run0.bind (run row27686Orientation.signs 2 0xa8418490))).map Grid.toRows)
private def box27686_24_gram1065_run32 : Option (Grid 12) := box27686_24_gram1065_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1065_run32_eq : (box27686_24_gram1065_run0.bind (run row27686Orientation.signs 2 0xa8418490)) = box27686_24_gram1065_run32 := by decide +kernel

private theorem box27686_24_gram1065_run : box27686_24_gram1064_left.bind (run row27686Orientation.signs 34 0xa841849081909810a48791749783807387a184a18091874190319174819397839873917387a184718741973140319174849397838473817387a19871a471437197317031) = box27686_24_gram1065_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa841849081909810a48791749783807387a184a18091874190319174819397839873917387a184718741973140319174849397838473817387a19871a471437197317031 box27686_24_gram1065_run0_eq (box27686_24_gram1065_run32_eq)

def box27686_24_gram1065 : Tree 12 := .close 34 0xa841849081909810a48791749783807387a184a18091874190319174819397839873917387a184718741973140319174849397838473817387a19871a471437197317031
private theorem box27686_24_gram1065_checked : box27686_24_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1064_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1065_run (by decide +kernel)

private def box27686_24_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1064_right.bind (run row27686Orientation.signs 32 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783827391738073a6537653635287a18471984091748493a98397835273817321738073637287a184a1537140313270984084a7817387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1066_run0 : Option (Grid 12) := box27686_24_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1066_run0_eq : (box27686_24_gram1064_right.bind (run row27686Orientation.signs 32 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783827391738073a6537653635287a18471984091748493a98397835273817321738073637287a184a1537140313270984084a7817387a175a1a471a37143717031)) = box27686_24_gram1066_run0 := by decide +kernel

private def box27686_24_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1066_run0.bind (run row27686Orientation.signs 30 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783))).map Grid.toRows)
private def box27686_24_gram1066_run32 : Option (Grid 12) := box27686_24_gram1066_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1066_run32_eq : (box27686_24_gram1066_run0.bind (run row27686Orientation.signs 30 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783)) = box27686_24_gram1066_run32 := by decide +kernel

private theorem box27686_24_gram1066_run : box27686_24_gram1064_right.bind (run row27686Orientation.signs 62 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783827391738073a6537653635287a18471984091748493a98397835273817321738073637287a184a1537140313270984084a7817387a175a1a471a37143717031) = box27686_24_gram1066_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783827391738073a6537653635287a18471984091748493a98397835273817321738073637287a184a1537140313270984084a7817387a175a1a471a37143717031 box27686_24_gram1066_run0_eq (box27686_24_gram1066_run32_eq)

def box27686_24_gram1066 : Tree 12 := .close 62 0x409898b696a5a9748673763287a1957184719731984086b963b996b8b3989174819397839173807387a19671973190318621984061a5917481939783827391738073a6537653635287a18471984091748493a98397835273817321738073637287a184a1537140313270984084a7817387a175a1a471a37143717031
private theorem box27686_24_gram1066_checked : box27686_24_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1064_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1066_run (by decide +kernel)

def box27686_24_gram1064 : Tree 12 := .split 29 0x917497839173817387a19840978384738173807387a19840849384738173807387a198408493817387a19840849384738173807387a1817387a1 1 7 (-60678974701468) box27686_24_gram1065 box27686_24_gram1066
private theorem box27686_24_gram1064_checked : box27686_24_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1063_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1064_run box27686_24_gram1064_left_eq box27686_24_gram1064_right_eq box27686_24_gram1065_checked box27686_24_gram1066_checked

private def box27686_24_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1063_right.bind (run row27686Orientation.signs 9 0x98408493984084a7807387a184a1a471a941))).map Grid.toRows)
private def box27686_24_gram1067_run0 : Option (Grid 12) := box27686_24_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1067_run0_eq : (box27686_24_gram1063_right.bind (run row27686Orientation.signs 9 0x98408493984084a7807387a184a1a471a941)) = box27686_24_gram1067_run0 := by decide +kernel

private theorem box27686_24_gram1067_run : box27686_24_gram1063_right.bind (run row27686Orientation.signs 9 0x98408493984084a7807387a184a1a471a941) = box27686_24_gram1067_run0 :=
  box27686_24_gram1067_run0_eq

private def box27686_24_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1067_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1067_left : Option (Grid 12) := box27686_24_gram1067_leftRows.map Grid.ofRows
private theorem box27686_24_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1067_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1067_left := by decide +kernel

private def box27686_24_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1067_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1067_right : Option (Grid 12) := box27686_24_gram1067_rightRows.map Grid.ofRows
private theorem box27686_24_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1067_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1067_right := by decide +kernel

private def box27686_24_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1067_left.bind (run row27686Orientation.signs 32 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a181937051874150413270914098a38493a983984363728471547153717051a341504140313270a940984084a787a38493a0738073914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1068_run0 : Option (Grid 12) := box27686_24_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1068_run0_eq : (box27686_24_gram1067_left.bind (run row27686Orientation.signs 32 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a181937051874150413270914098a38493a983984363728471547153717051a341504140313270a940984084a787a38493a0738073914375a154a1a471a37143717031)) = box27686_24_gram1068_run0 := by decide +kernel

private def box27686_24_gram1068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1068_run0.bind (run row27686Orientation.signs 32 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a18193))).map Grid.toRows)
private def box27686_24_gram1068_run32 : Option (Grid 12) := box27686_24_gram1068_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1068_run32_eq : (box27686_24_gram1068_run0.bind (run row27686Orientation.signs 32 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a18193)) = box27686_24_gram1068_run32 := by decide +kernel

private def box27686_24_gram1068_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1068_run32.bind (run row27686Orientation.signs 23 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8))).map Grid.toRows)
private def box27686_24_gram1068_run64 : Option (Grid 12) := box27686_24_gram1068_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1068_run64_eq : (box27686_24_gram1068_run32.bind (run row27686Orientation.signs 23 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8)) = box27686_24_gram1068_run64 := by decide +kernel

private theorem box27686_24_gram1068_run : box27686_24_gram1067_left.bind (run row27686Orientation.signs 87 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a181937051874150413270914098a38493a983984363728471547153717051a341504140313270a940984084a787a38493a0738073914375a154a1a471a37143717031) = box27686_24_gram1068_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a181937051874150413270914098a38493a983984363728471547153717051a341504140313270a940984084a787a38493a0738073914375a154a1a471a37143717031 box27686_24_gram1068_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a18193 box27686_24_gram1068_run32_eq (box27686_24_gram1068_run64_eq))

def box27686_24_gram1068 : Tree 12 := .close 87 0x61a9a6b896b8a695a68586756175a9749174978398738673763287a185a1ba81a481957185719731327063b996b8b398b198709491748193978387a190318621984061a5b193819382739173a6537653635280918471874190319840b3989174978352732173807387a184a181937051874150413270914098a38493a983984363728471547153717051a341504140313270a940984084a787a38493a0738073914375a154a1a471a37143717031
private theorem box27686_24_gram1068_checked : box27686_24_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1067_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1068_run (by decide +kernel)

private def box27686_24_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1067_right.bind (run row27686Orientation.signs 32 0x847187a1957181939783984084718193807387a19840819384719840807387a18471817387a1817387a191409574849352738173637287a15471537140313270984084a787a3849381738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1069_run0 : Option (Grid 12) := box27686_24_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1069_run0_eq : (box27686_24_gram1067_right.bind (run row27686Orientation.signs 32 0x847187a1957181939783984084718193807387a19840819384719840807387a18471817387a1817387a191409574849352738173637287a15471537140313270984084a787a3849381738073914387a175a1a471a37143717031)) = box27686_24_gram1069_run0 := by decide +kernel

private def box27686_24_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1069_run0.bind (run row27686Orientation.signs 13 0x847187a1957181939783984084718193807387a1984081938471))).map Grid.toRows)
private def box27686_24_gram1069_run32 : Option (Grid 12) := box27686_24_gram1069_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1069_run32_eq : (box27686_24_gram1069_run0.bind (run row27686Orientation.signs 13 0x847187a1957181939783984084718193807387a1984081938471)) = box27686_24_gram1069_run32 := by decide +kernel

private theorem box27686_24_gram1069_run : box27686_24_gram1067_right.bind (run row27686Orientation.signs 45 0x847187a1957181939783984084718193807387a19840819384719840807387a18471817387a1817387a191409574849352738173637287a15471537140313270984084a787a3849381738073914387a175a1a471a37143717031) = box27686_24_gram1069_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x847187a1957181939783984084718193807387a19840819384719840807387a18471817387a1817387a191409574849352738173637287a15471537140313270984084a787a3849381738073914387a175a1a471a37143717031 box27686_24_gram1069_run0_eq (box27686_24_gram1069_run32_eq)

private def box27686_24_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1069_run32 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1069_left : Option (Grid 12) := box27686_24_gram1069_leftRows.map Grid.ofRows
private theorem box27686_24_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1069_run32 0 0 3 7 (48816410066278) false = box27686_24_gram1069_left := by decide +kernel

private def box27686_24_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1069_run32 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1069_right : Option (Grid 12) := box27686_24_gram1069_rightRows.map Grid.ofRows
private theorem box27686_24_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1069_run32 0 0 3 7 (48816410066278) true = box27686_24_gram1069_right := by decide +kernel

private def box27686_24_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1069_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b3985273817321738073904387a1967184719731403186213270984061a587a38493a9839783827381732173a0738073a65376539543914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1070_run0 : Option (Grid 12) := box27686_24_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1070_run0_eq : (box27686_24_gram1069_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b3985273817321738073904387a1967184719731403186213270984061a587a38493a9839783827381732173a0738073a65376539543914390436352a3715371437170313270)) = box27686_24_gram1070_run0 := by decide +kernel

private def box27686_24_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1070_run0.bind (run row27686Orientation.signs 21 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b39852738173))).map Grid.toRows)
private def box27686_24_gram1070_run32 : Option (Grid 12) := box27686_24_gram1070_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1070_run32_eq : (box27686_24_gram1070_run0.bind (run row27686Orientation.signs 21 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b39852738173)) = box27686_24_gram1070_run32 := by decide +kernel

private theorem box27686_24_gram1070_run : box27686_24_gram1069_left.bind (run row27686Orientation.signs 53 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b3985273817321738073904387a1967184719731403186213270984061a587a38493a9839783827381732173a0738073a65376539543914390436352a3715371437170313270) = box27686_24_gram1070_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b3985273817321738073904387a1967184719731403186213270984061a587a38493a9839783827381732173a0738073a65376539543914390436352a3715371437170313270 box27686_24_gram1070_run0_eq (box27686_24_gram1070_run32_eq)

def box27686_24_gram1070 : Tree 12 := .close 53 0x98b696a586a5a6938573635287a19671957185717621a94098409140321086b963b996b8b3985273817321738073904387a1967184719731403186213270984061a587a38493a9839783827381732173a0738073a65376539543914390436352a3715371437170313270
private theorem box27686_24_gram1070_checked : box27686_24_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1069_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1070_run (by decide +kernel)

private def box27686_24_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1069_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621984096b861a581938273527391732173904397314031a62186213270984061a59783a2738273817321738073a6537653914390436352a371437170313270))).map Grid.toRows)
private def box27686_24_gram1071_run0 : Option (Grid 12) := box27686_24_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1071_run0_eq : (box27686_24_gram1069_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66352967186217621984096b861a581938273527391732173904397314031a62186213270984061a59783a2738273817321738073a6537653914390436352a371437170313270)) = box27686_24_gram1071_run0 := by decide +kernel

private def box27686_24_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1071_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6635296718621))).map Grid.toRows)
private def box27686_24_gram1071_run32 : Option (Grid 12) := box27686_24_gram1071_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1071_run32_eq : (box27686_24_gram1071_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6635296718621)) = box27686_24_gram1071_run32 := by decide +kernel

private theorem box27686_24_gram1071_run : box27686_24_gram1069_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b66352967186217621984096b861a581938273527391732173904397314031a62186213270984061a59783a2738273817321738073a6537653914390436352a371437170313270) = box27686_24_gram1071_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b66352967186217621984096b861a581938273527391732173904397314031a62186213270984061a59783a2738273817321738073a6537653914390436352a371437170313270 box27686_24_gram1071_run0_eq (box27686_24_gram1071_run32_eq)

def box27686_24_gram1071 : Tree 12 := .close 39 0x63b996b8b39898b66352967186217621984096b861a581938273527391732173904397314031a62186213270984061a59783a2738273817321738073a6537653914390436352a371437170313270
private theorem box27686_24_gram1071_checked : box27686_24_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1069_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1071_run (by decide +kernel)

def box27686_24_gram1069 : Tree 12 := .split 45 0x847187a1957181939783984084718193807387a19840819384719840807387a18471817387a1817387a191409574849352738173637287a15471537140313270984084a787a3849381738073914387a175a1a471a37143717031 3 7 (48816410066278) box27686_24_gram1070 box27686_24_gram1071
private theorem box27686_24_gram1069_checked : box27686_24_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1067_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1069_run box27686_24_gram1069_left_eq box27686_24_gram1069_right_eq box27686_24_gram1070_checked box27686_24_gram1071_checked

def box27686_24_gram1067 : Tree 12 := .split 9 0x98408493984084a7807387a184a1a471a941 1 7 (-60678974701468) box27686_24_gram1068 box27686_24_gram1069
private theorem box27686_24_gram1067_checked : box27686_24_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1063_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1067_run box27686_24_gram1067_left_eq box27686_24_gram1067_right_eq box27686_24_gram1068_checked box27686_24_gram1069_checked

def box27686_24_gram1063 : Tree 12 := .split 4 0x403187a3a3714371 1 10 (106133392324145) box27686_24_gram1064 box27686_24_gram1067
private theorem box27686_24_gram1063_checked : box27686_24_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1062_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1063_run box27686_24_gram1063_left_eq box27686_24_gram1063_right_eq box27686_24_gram1064_checked box27686_24_gram1067_checked

private def box27686_24_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1062_right.bind (run row27686Orientation.signs 7 0x6372403187a3a371437170313270))).map Grid.toRows)
private def box27686_24_gram1072_run0 : Option (Grid 12) := box27686_24_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1072_run0_eq : (box27686_24_gram1062_right.bind (run row27686Orientation.signs 7 0x6372403187a3a371437170313270)) = box27686_24_gram1072_run0 := by decide +kernel

private theorem box27686_24_gram1072_run : box27686_24_gram1062_right.bind (run row27686Orientation.signs 7 0x6372403187a3a371437170313270) = box27686_24_gram1072_run0 :=
  box27686_24_gram1072_run0_eq

private def box27686_24_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1072_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1072_left : Option (Grid 12) := box27686_24_gram1072_leftRows.map Grid.ofRows
private theorem box27686_24_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1072_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1072_left := by decide +kernel

private def box27686_24_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1072_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1072_right : Option (Grid 12) := box27686_24_gram1072_rightRows.map Grid.ofRows
private theorem box27686_24_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1072_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1072_right := by decide +kernel

private def box27686_24_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1072_left.bind (run row27686Orientation.signs 6 0x9840849398308473807387a1))).map Grid.toRows)
private def box27686_24_gram1073_run0 : Option (Grid 12) := box27686_24_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1073_run0_eq : (box27686_24_gram1072_left.bind (run row27686Orientation.signs 6 0x9840849398308473807387a1)) = box27686_24_gram1073_run0 := by decide +kernel

private theorem box27686_24_gram1073_run : box27686_24_gram1072_left.bind (run row27686Orientation.signs 6 0x9840849398308473807387a1) = box27686_24_gram1073_run0 :=
  box27686_24_gram1073_run0_eq

private def box27686_24_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1073_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1073_left : Option (Grid 12) := box27686_24_gram1073_leftRows.map Grid.ofRows
private theorem box27686_24_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1073_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1073_left := by decide +kernel

private def box27686_24_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1073_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1073_right : Option (Grid 12) := box27686_24_gram1073_rightRows.map Grid.ofRows
private theorem box27686_24_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1073_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1073_right := by decide +kernel

private def box27686_24_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1073_left.bind (run row27686Orientation.signs 28 0xa981a971987197318190918091749783807387a187418493819391739843847198a084a0a94091748493a9839783a07387a1a47143717031))).map Grid.toRows)
private def box27686_24_gram1074_run0 : Option (Grid 12) := box27686_24_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1074_run0_eq : (box27686_24_gram1073_left.bind (run row27686Orientation.signs 28 0xa981a971987197318190918091749783807387a187418493819391739843847198a084a0a94091748493a9839783a07387a1a47143717031)) = box27686_24_gram1074_run0 := by decide +kernel

private theorem box27686_24_gram1074_run : box27686_24_gram1073_left.bind (run row27686Orientation.signs 28 0xa981a971987197318190918091749783807387a187418493819391739843847198a084a0a94091748493a9839783a07387a1a47143717031) = box27686_24_gram1074_run0 :=
  box27686_24_gram1074_run0_eq

def box27686_24_gram1074 : Tree 12 := .close 28 0xa981a971987197318190918091749783807387a187418493819391739843847198a084a0a94091748493a9839783a07387a1a47143717031
private theorem box27686_24_gram1074_checked : box27686_24_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1073_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1074_run (by decide +kernel)

private def box27686_24_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1073_right.bind (run row27686Orientation.signs 32 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273917387a184a19840917484938193a9839783217380739843637287a184a15371534140313270984084a7817376539143a07287a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1075_run0 : Option (Grid 12) := box27686_24_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1075_run0_eq : (box27686_24_gram1073_right.bind (run row27686Orientation.signs 32 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273917387a184a19840917484938193a9839783217380739843637287a184a15371534140313270984084a7817376539143a07287a175a154a1a471a37143717031)) = box27686_24_gram1075_run0 := by decide +kernel

private def box27686_24_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1075_run0.bind (run row27686Orientation.signs 32 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273))).map Grid.toRows)
private def box27686_24_gram1075_run32 : Option (Grid 12) := box27686_24_gram1075_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1075_run32_eq : (box27686_24_gram1075_run0.bind (run row27686Orientation.signs 32 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273)) = box27686_24_gram1075_run32 := by decide +kernel

private def box27686_24_gram1075_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1075_run32.bind (run row27686Orientation.signs 23 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731))).map Grid.toRows)
private def box27686_24_gram1075_run64 : Option (Grid 12) := box27686_24_gram1075_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1075_run64_eq : (box27686_24_gram1075_run32.bind (run row27686Orientation.signs 23 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731)) = box27686_24_gram1075_run64 := by decide +kernel

private theorem box27686_24_gram1075_run : box27686_24_gram1073_right.bind (run row27686Orientation.signs 87 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273917387a184a19840917484938193a9839783217380739843637287a184a15371534140313270984084a7817376539143a07287a175a154a1a471a37143717031) = box27686_24_gram1075_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273917387a184a19840917484938193a9839783217380739843637287a184a15371534140313270984084a7817376539143a07287a175a154a1a471a37143717031 box27686_24_gram1075_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273 box27686_24_gram1075_run32_eq (box27686_24_gram1075_run64_eq))

def box27686_24_gram1075 : Tree 12 := .close 87 0x7632769196717651762063a961a960a996b8a695a6856175a9749174978386736072763287a1a081957185719731984063b996b8b3989174819397839173807387a1847190318621984061a5917481939783827391738073a6537653635287a18471874190319174819397835273917387a184a19840917484938193a9839783217380739843637287a184a15371534140313270984084a7817376539143a07287a175a154a1a471a37143717031
private theorem box27686_24_gram1075_checked : box27686_24_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1073_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1075_run (by decide +kernel)

def box27686_24_gram1073 : Tree 12 := .split 6 0x9840849398308473807387a1 1 7 (-60678974701468) box27686_24_gram1074 box27686_24_gram1075
private theorem box27686_24_gram1073_checked : box27686_24_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1072_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1073_run box27686_24_gram1073_left_eq box27686_24_gram1073_right_eq box27686_24_gram1074_checked box27686_24_gram1075_checked

private def box27686_24_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1072_right.bind (run row27686Orientation.signs 8 0x984084a7807387a1847187a3a371a941))).map Grid.toRows)
private def box27686_24_gram1076_run0 : Option (Grid 12) := box27686_24_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1076_run0_eq : (box27686_24_gram1072_right.bind (run row27686Orientation.signs 8 0x984084a7807387a1847187a3a371a941)) = box27686_24_gram1076_run0 := by decide +kernel

private theorem box27686_24_gram1076_run : box27686_24_gram1072_right.bind (run row27686Orientation.signs 8 0x984084a7807387a1847187a3a371a941) = box27686_24_gram1076_run0 :=
  box27686_24_gram1076_run0_eq

private def box27686_24_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1076_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1076_left : Option (Grid 12) := box27686_24_gram1076_leftRows.map Grid.ofRows
private theorem box27686_24_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1076_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1076_left := by decide +kernel

private def box27686_24_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1076_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1076_right : Option (Grid 12) := box27686_24_gram1076_rightRows.map Grid.ofRows
private theorem box27686_24_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1076_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1076_right := by decide +kernel

private def box27686_24_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1076_left.bind (run row27686Orientation.signs 32 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a1874198409174819397839173807387a184a1705198a384938193a98397835073984384715371403184a0a940984084a787a38493a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1077_run0 : Option (Grid 12) := box27686_24_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1077_run0_eq : (box27686_24_gram1076_left.bind (run row27686Orientation.signs 32 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a1874198409174819397839173807387a184a1705198a384938193a98397835073984384715371403184a0a940984084a787a38493a0738073914375a1a471a37143717031)) = box27686_24_gram1077_run0 := by decide +kernel

private def box27686_24_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1077_run0.bind (run row27686Orientation.signs 32 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a187419840))).map Grid.toRows)
private def box27686_24_gram1077_run32 : Option (Grid 12) := box27686_24_gram1077_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1077_run32_eq : (box27686_24_gram1077_run0.bind (run row27686Orientation.signs 32 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a187419840)) = box27686_24_gram1077_run32 := by decide +kernel

private def box27686_24_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1077_run32.bind (run row27686Orientation.signs 5 0x87a18791978198719731))).map Grid.toRows)
private def box27686_24_gram1077_run64 : Option (Grid 12) := box27686_24_gram1077_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1077_run64_eq : (box27686_24_gram1077_run32.bind (run row27686Orientation.signs 5 0x87a18791978198719731)) = box27686_24_gram1077_run64 := by decide +kernel

private theorem box27686_24_gram1077_run : box27686_24_gram1076_left.bind (run row27686Orientation.signs 69 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a1874198409174819397839173807387a184a1705198a384938193a98397835073984384715371403184a0a940984084a787a38493a0738073914375a1a471a37143717031) = box27686_24_gram1077_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a1874198409174819397839173807387a184a1705198a384938193a98397835073984384715371403184a0a940984084a787a38493a0738073914375a1a471a37143717031 box27686_24_gram1077_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a187419840 box27686_24_gram1077_run32_eq (box27686_24_gram1077_run64_eq))

def box27686_24_gram1077 : Tree 12 := .close 69 0x87a1879197819871973191a87194a9749174819397839873917387a1a981a481874197318490981091748193978398739173807387a1874197319031917481939783917387a1874198409174819397839173807387a184a1705198a384938193a98397835073984384715371403184a0a940984084a787a38493a0738073914375a1a471a37143717031
private theorem box27686_24_gram1077_checked : box27686_24_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1076_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1077_run (by decide +kernel)

private def box27686_24_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1076_right.bind (run row27686Orientation.signs 32 0x807387a1847181939840847187a18193984084a05273807387a1a0515341503191408493507363725471537140313270984084a787a38493a0737653914375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1078_run0 : Option (Grid 12) := box27686_24_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1078_run0_eq : (box27686_24_gram1076_right.bind (run row27686Orientation.signs 32 0x807387a1847181939840847187a18193984084a05273807387a1a0515341503191408493507363725471537140313270984084a787a38493a0737653914375a1a471a37143717031)) = box27686_24_gram1078_run0 := by decide +kernel

private def box27686_24_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1078_run0.bind (run row27686Orientation.signs 4 0x807387a184718193))).map Grid.toRows)
private def box27686_24_gram1078_run32 : Option (Grid 12) := box27686_24_gram1078_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1078_run32_eq : (box27686_24_gram1078_run0.bind (run row27686Orientation.signs 4 0x807387a184718193)) = box27686_24_gram1078_run32 := by decide +kernel

private theorem box27686_24_gram1078_run : box27686_24_gram1076_right.bind (run row27686Orientation.signs 36 0x807387a1847181939840847187a18193984084a05273807387a1a0515341503191408493507363725471537140313270984084a787a38493a0737653914375a1a471a37143717031) = box27686_24_gram1078_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x807387a1847181939840847187a18193984084a05273807387a1a0515341503191408493507363725471537140313270984084a787a38493a0737653914375a1a471a37143717031 box27686_24_gram1078_run0_eq (box27686_24_gram1078_run32_eq)

private def box27686_24_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1078_run32 0 0 3 7 (60637848726196) false).map Grid.toRows)
private def box27686_24_gram1078_left : Option (Grid 12) := box27686_24_gram1078_leftRows.map Grid.ofRows
private theorem box27686_24_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1078_run32 0 0 3 7 (60637848726196) false = box27686_24_gram1078_left := by decide +kernel

private def box27686_24_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1078_run32 0 0 3 7 (60637848726196) true).map Grid.toRows)
private def box27686_24_gram1078_right : Option (Grid 12) := box27686_24_gram1078_rightRows.map Grid.ofRows
private theorem box27686_24_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1078_run32 0 0 3 7 (60637848726196) true = box27686_24_gram1078_right := by decide +kernel

private def box27686_24_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1078_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273917321738073a6537653635287a18471403186213270a940984061a587a3849381939783827352732173a073a653914390436352a37153714371703132709840))).map Grid.toRows)
private def box27686_24_gram1079_run0 : Option (Grid 12) := box27686_24_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1079_run0_eq : (box27686_24_gram1078_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273917321738073a6537653635287a18471403186213270a940984061a587a3849381939783827352732173a073a653914390436352a37153714371703132709840)) = box27686_24_gram1079_run0 := by decide +kernel

private def box27686_24_gram1079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1079_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273))).map Grid.toRows)
private def box27686_24_gram1079_run32 : Option (Grid 12) := box27686_24_gram1079_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1079_run32_eq : (box27686_24_gram1079_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273)) = box27686_24_gram1079_run32 := by decide +kernel

private theorem box27686_24_gram1079_run : box27686_24_gram1078_left.bind (run row27686Orientation.signs 53 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273917321738073a6537653635287a18471403186213270a940984061a587a3849381939783827352732173a073a653914390436352a37153714371703132709840) = box27686_24_gram1079_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273917321738073a6537653635287a18471403186213270a940984061a587a3849381939783827352732173a073a653914390436352a37153714371703132709840 box27686_24_gram1079_run0_eq (box27686_24_gram1079_run32_eq)

def box27686_24_gram1079 : Tree 12 := .close 53 0x862186b996b898b6617581938273917387a19671973186217621984096b861a5917498a3819397838273917321738073a6537653635287a18471403186213270a940984061a587a3849381939783827352732173a073a653914390436352a37153714371703132709840
private theorem box27686_24_gram1079_checked : box27686_24_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1078_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1079_run (by decide +kernel)

private def box27686_24_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1078_right.bind (run row27686Orientation.signs 30 0x826186b996b861759671973186217621984061a591749783827321738073a65376539043635287a1847132708493819352739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1080_run0 : Option (Grid 12) := box27686_24_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1080_run0_eq : (box27686_24_gram1078_right.bind (run row27686Orientation.signs 30 0x826186b996b861759671973186217621984061a591749783827321738073a65376539043635287a1847132708493819352739143a371537143717031)) = box27686_24_gram1080_run0 := by decide +kernel

private theorem box27686_24_gram1080_run : box27686_24_gram1078_right.bind (run row27686Orientation.signs 30 0x826186b996b861759671973186217621984061a591749783827321738073a65376539043635287a1847132708493819352739143a371537143717031) = box27686_24_gram1080_run0 :=
  box27686_24_gram1080_run0_eq

def box27686_24_gram1080 : Tree 12 := .close 30 0x826186b996b861759671973186217621984061a591749783827321738073a65376539043635287a1847132708493819352739143a371537143717031
private theorem box27686_24_gram1080_checked : box27686_24_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1080_run (by decide +kernel)

def box27686_24_gram1078 : Tree 12 := .split 36 0x807387a1847181939840847187a18193984084a05273807387a1a0515341503191408493507363725471537140313270984084a787a38493a0737653914375a1a471a37143717031 3 7 (60637848726196) box27686_24_gram1079 box27686_24_gram1080
private theorem box27686_24_gram1078_checked : box27686_24_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1076_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1078_run box27686_24_gram1078_left_eq box27686_24_gram1078_right_eq box27686_24_gram1079_checked box27686_24_gram1080_checked

def box27686_24_gram1076 : Tree 12 := .split 8 0x984084a7807387a1847187a3a371a941 1 7 (-60678974701468) box27686_24_gram1077 box27686_24_gram1078
private theorem box27686_24_gram1076_checked : box27686_24_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1072_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1076_run box27686_24_gram1076_left_eq box27686_24_gram1076_right_eq box27686_24_gram1077_checked box27686_24_gram1078_checked

def box27686_24_gram1072 : Tree 12 := .split 7 0x6372403187a3a371437170313270 1 10 (106133392324145) box27686_24_gram1073 box27686_24_gram1076
private theorem box27686_24_gram1072_checked : box27686_24_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1062_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1072_run box27686_24_gram1072_left_eq box27686_24_gram1072_right_eq box27686_24_gram1073_checked box27686_24_gram1076_checked

def box27686_24_gram1062 : Tree 12 := .split 3 0x43a7a471a371 3 7 (54727129396237) box27686_24_gram1063 box27686_24_gram1072
theorem box27686_24_gram1062_checked : box27686_24_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1058_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1062_run box27686_24_gram1062_left_eq box27686_24_gram1062_right_eq box27686_24_gram1063_checked box27686_24_gram1072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
