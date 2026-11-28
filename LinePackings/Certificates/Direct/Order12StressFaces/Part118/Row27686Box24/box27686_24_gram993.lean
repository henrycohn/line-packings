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
private def box27686_24_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_24_gram993_run0 : Option (Grid 12) := box27686_24_gram993_run0Rows.map Grid.ofRows
private theorem box27686_24_gram993_run0_eq : (box27686_24_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_24_gram993_run0 := by decide +kernel

private theorem box27686_24_gram993_run : box27686_24_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_24_gram993_run0 :=
  box27686_24_gram993_run0_eq

private def box27686_24_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram993_run0 0 0 3 7 (54727129396237) false).map Grid.toRows)
private def box27686_24_gram993_left : Option (Grid 12) := box27686_24_gram993_leftRows.map Grid.ofRows
private theorem box27686_24_gram993_left_eq : splitChild? row27686Orientation.signs box27686_24_gram993_run0 0 0 3 7 (54727129396237) false = box27686_24_gram993_left := by decide +kernel

private def box27686_24_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram993_run0 0 0 3 7 (54727129396237) true).map Grid.toRows)
private def box27686_24_gram993_right : Option (Grid 12) := box27686_24_gram993_rightRows.map Grid.ofRows
private theorem box27686_24_gram993_right_eq : splitChild? row27686Orientation.signs box27686_24_gram993_run0 0 0 3 7 (54727129396237) true = box27686_24_gram993_right := by decide +kernel

private def box27686_24_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram993_left.bind (run row27686Orientation.signs 32 0x978321737653987121303210917497839173987121303210917497839173817387a198302130321084a79783817321738073703287a19830213032108173217380736372703287a12130))).map Grid.toRows)
private def box27686_24_gram994_run0 : Option (Grid 12) := box27686_24_gram994_run0Rows.map Grid.ofRows
private theorem box27686_24_gram994_run0_eq : (box27686_24_gram993_left.bind (run row27686Orientation.signs 32 0x978321737653987121303210917497839173987121303210917497839173817387a198302130321084a79783817321738073703287a19830213032108173217380736372703287a12130)) = box27686_24_gram994_run0 := by decide +kernel

private def box27686_24_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram994_run0.bind (run row27686Orientation.signs 5 0x97832173765398712130))).map Grid.toRows)
private def box27686_24_gram994_run32 : Option (Grid 12) := box27686_24_gram994_run32Rows.map Grid.ofRows
private theorem box27686_24_gram994_run32_eq : (box27686_24_gram994_run0.bind (run row27686Orientation.signs 5 0x97832173765398712130)) = box27686_24_gram994_run32 := by decide +kernel

private theorem box27686_24_gram994_run : box27686_24_gram993_left.bind (run row27686Orientation.signs 37 0x978321737653987121303210917497839173987121303210917497839173817387a198302130321084a79783817321738073703287a19830213032108173217380736372703287a12130) = box27686_24_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x978321737653987121303210917497839173987121303210917497839173817387a198302130321084a79783817321738073703287a19830213032108173217380736372703287a12130 box27686_24_gram994_run0_eq (box27686_24_gram994_run32_eq)

private def box27686_24_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram994_run32 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram994_left : Option (Grid 12) := box27686_24_gram994_leftRows.map Grid.ofRows
private theorem box27686_24_gram994_left_eq : splitChild? row27686Orientation.signs box27686_24_gram994_run32 0 0 1 7 (-37951765890128) false = box27686_24_gram994_left := by decide +kernel

private def box27686_24_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram994_run32 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram994_right : Option (Grid 12) := box27686_24_gram994_rightRows.map Grid.ofRows
private theorem box27686_24_gram994_right_eq : splitChild? row27686Orientation.signs box27686_24_gram994_run32 0 0 1 7 (-37951765890128) true = box27686_24_gram994_right := by decide +kernel

private def box27686_24_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram994_left.bind (run row27686Orientation.signs 32 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a1879143918091b7819871847143719271973192317031867032106087b794b1947194b18491749783917381732173807376536372607287a175a184a1a471703184903210))).map Grid.toRows)
private def box27686_24_gram995_run0 : Option (Grid 12) := box27686_24_gram995_run0Rows.map Grid.ofRows
private theorem box27686_24_gram995_run0_eq : (box27686_24_gram994_left.bind (run row27686Orientation.signs 32 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a1879143918091b7819871847143719271973192317031867032106087b794b1947194b18491749783917381732173807376536372607287a175a184a1a471703184903210)) = box27686_24_gram995_run0 := by decide +kernel

private def box27686_24_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram995_run0.bind (run row27686Orientation.signs 30 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a187914391))).map Grid.toRows)
private def box27686_24_gram995_run32 : Option (Grid 12) := box27686_24_gram995_run32Rows.map Grid.ofRows
private theorem box27686_24_gram995_run32_eq : (box27686_24_gram995_run0.bind (run row27686Orientation.signs 30 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a187914391)) = box27686_24_gram995_run32 := by decide +kernel

private theorem box27686_24_gram995_run : box27686_24_gram994_left.bind (run row27686Orientation.signs 62 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a1879143918091b7819871847143719271973192317031867032106087b794b1947194b18491749783917381732173807376536372607287a175a184a1a471703184903210) = box27686_24_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a1879143918091b7819871847143719271973192317031867032106087b794b1947194b18491749783917381732173807376536372607287a175a184a1a471703184903210 box27686_24_gram995_run0_eq (box27686_24_gram995_run32_eq)

def box27686_24_gram995 : Tree 12 := .close 62 0xb26363b2b382b362b2812180321063b982b996b892b8b398b298b198b297b1849174849381939783927382739173817321738073637287a1879143918091b7819871847143719271973192317031867032106087b794b1947194b18491749783917381732173807376536372607287a175a184a1a471703184903210
private theorem box27686_24_gram995_checked : box27686_24_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram995_run (by decide +kernel)

private def box27686_24_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram994_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b18386736372763287a1637161828640213063203210618764a5b7948273817321738073a65376536372607287a175a184a1a4715471a371537140717541703184903210))).map Grid.toRows)
private def box27686_24_gram996_run0 : Option (Grid 12) := box27686_24_gram996_run0Rows.map Grid.ofRows
private theorem box27686_24_gram996_run0_eq : (box27686_24_gram994_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b18386736372763287a1637161828640213063203210618764a5b7948273817321738073a65376536372607287a175a184a1a4715471a371537140717541703184903210)) = box27686_24_gram996_run0 := by decide +kernel

private def box27686_24_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram996_run0.bind (run row27686Orientation.signs 18 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b1838673))).map Grid.toRows)
private def box27686_24_gram996_run32 : Option (Grid 12) := box27686_24_gram996_run32Rows.map Grid.ofRows
private theorem box27686_24_gram996_run32_eq : (box27686_24_gram996_run0.bind (run row27686Orientation.signs 18 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b1838673)) = box27686_24_gram996_run32 := by decide +kernel

private theorem box27686_24_gram996_run : box27686_24_gram994_right.bind (run row27686Orientation.signs 50 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b18386736372763287a1637161828640213063203210618764a5b7948273817321738073a65376536372607287a175a184a1a4715471a371537140717541703184903210) = box27686_24_gram996_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b18386736372763287a1637161828640213063203210618764a5b7948273817321738073a65376536372607287a175a184a1a4715471a371537140717541703184903210 box27686_24_gram996_run0_eq (box27686_24_gram996_run32_eq)

def box27686_24_gram996 : Tree 12 := .close 50 0x31203287218782b6b276867376326387b786867363727632b78132106387b184b18386736372763287a1637161828640213063203210618764a5b7948273817321738073a65376536372607287a175a184a1a4715471a371537140717541703184903210
private theorem box27686_24_gram996_checked : box27686_24_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram996_run (by decide +kernel)

def box27686_24_gram994 : Tree 12 := .split 37 0x978321737653987121303210917497839173987121303210917497839173817387a198302130321084a79783817321738073703287a19830213032108173217380736372703287a12130 1 7 (-37951765890128) box27686_24_gram995 box27686_24_gram996
private theorem box27686_24_gram994_checked : box27686_24_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram994_run box27686_24_gram994_left_eq box27686_24_gram994_right_eq box27686_24_gram995_checked box27686_24_gram996_checked

private def box27686_24_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram993_right.bind (run row27686Orientation.signs 9 0x84a7978398302173807387a1817387a17031))).map Grid.toRows)
private def box27686_24_gram997_run0 : Option (Grid 12) := box27686_24_gram997_run0Rows.map Grid.ofRows
private theorem box27686_24_gram997_run0_eq : (box27686_24_gram993_right.bind (run row27686Orientation.signs 9 0x84a7978398302173807387a1817387a17031)) = box27686_24_gram997_run0 := by decide +kernel

private theorem box27686_24_gram997_run : box27686_24_gram993_right.bind (run row27686Orientation.signs 9 0x84a7978398302173807387a1817387a17031) = box27686_24_gram997_run0 :=
  box27686_24_gram997_run0_eq

private def box27686_24_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram997_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram997_left : Option (Grid 12) := box27686_24_gram997_leftRows.map Grid.ofRows
private theorem box27686_24_gram997_left_eq : splitChild? row27686Orientation.signs box27686_24_gram997_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram997_left := by decide +kernel

private def box27686_24_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram997_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram997_right : Option (Grid 12) := box27686_24_gram997_rightRows.map Grid.ofRows
private theorem box27686_24_gram997_right_eq : splitChild? row27686Orientation.signs box27686_24_gram997_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram997_right := by decide +kernel

private def box27686_24_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram997_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984071948193978391838173807387a180914081987184719731903184909810917491738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_24_gram998_run0 : Option (Grid 12) := box27686_24_gram998_run0Rows.map Grid.ofRows
private theorem box27686_24_gram998_run0_eq : (box27686_24_gram997_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984071948193978391838173807387a180914081987184719731903184909810917491738173807387a184a1a4717031)) = box27686_24_gram998_run0 := by decide +kernel

private theorem box27686_24_gram998_run : box27686_24_gram997_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984071948193978391838173807387a180914081987184719731903184909810917491738173807387a184a1a4717031) = box27686_24_gram998_run0 :=
  box27686_24_gram998_run0_eq

def box27686_24_gram998 : Tree 12 := .close 28 0x8174817387a18490984071948193978391838173807387a180914081987184719731903184909810917491738173807387a184a1a4717031
private theorem box27686_24_gram998_checked : box27686_24_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram998_run (by decide +kernel)

private def box27686_24_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram997_right.bind (run row27686Orientation.signs 32 0x4081854184908640321064a59783a65363729840213032107653637284a14081849021303210817321738073765387a184a1213063203210b3a884a7817321736072a4715471a371537140717541703121303210))).map Grid.toRows)
private def box27686_24_gram999_run0 : Option (Grid 12) := box27686_24_gram999_run0Rows.map Grid.ofRows
private theorem box27686_24_gram999_run0_eq : (box27686_24_gram997_right.bind (run row27686Orientation.signs 32 0x4081854184908640321064a59783a65363729840213032107653637284a14081849021303210817321738073765387a184a1213063203210b3a884a7817321736072a4715471a371537140717541703121303210)) = box27686_24_gram999_run0 := by decide +kernel

private def box27686_24_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram999_run0.bind (run row27686Orientation.signs 10 0x4081854184908640321064a59783a65363729840))).map Grid.toRows)
private def box27686_24_gram999_run32 : Option (Grid 12) := box27686_24_gram999_run32Rows.map Grid.ofRows
private theorem box27686_24_gram999_run32_eq : (box27686_24_gram999_run0.bind (run row27686Orientation.signs 10 0x4081854184908640321064a59783a65363729840)) = box27686_24_gram999_run32 := by decide +kernel

private theorem box27686_24_gram999_run : box27686_24_gram997_right.bind (run row27686Orientation.signs 42 0x4081854184908640321064a59783a65363729840213032107653637284a14081849021303210817321738073765387a184a1213063203210b3a884a7817321736072a4715471a371537140717541703121303210) = box27686_24_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x4081854184908640321064a59783a65363729840213032107653637284a14081849021303210817321738073765387a184a1213063203210b3a884a7817321736072a4715471a371537140717541703121303210 box27686_24_gram999_run0_eq (box27686_24_gram999_run32_eq)

private def box27686_24_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram999_run32 0 0 1 10 (37951765890127) false).map Grid.toRows)
private def box27686_24_gram999_left : Option (Grid 12) := box27686_24_gram999_leftRows.map Grid.ofRows
private theorem box27686_24_gram999_left_eq : splitChild? row27686Orientation.signs box27686_24_gram999_run32 0 0 1 10 (37951765890127) false = box27686_24_gram999_left := by decide +kernel

private def box27686_24_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram999_run32 0 0 1 10 (37951765890127) true).map Grid.toRows)
private def box27686_24_gram999_right : Option (Grid 12) := box27686_24_gram999_rightRows.map Grid.ofRows
private theorem box27686_24_gram999_right_eq : splitChild? row27686Orientation.signs box27686_24_gram999_run32 0 0 1 10 (37951765890127) true = box27686_24_gram999_right := by decide +kernel

private def box27686_24_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram999_left.bind (run row27686Orientation.signs 32 0x82b6b28586738273b2536372763287a186b996b86387b58686739653637276325371754198406387637595749573857381738073765387a175a184a154a152a1a471a451))).map Grid.toRows)
private def box27686_24_gram1000_run0 : Option (Grid 12) := box27686_24_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1000_run0_eq : (box27686_24_gram999_left.bind (run row27686Orientation.signs 32 0x82b6b28586738273b2536372763287a186b996b86387b58686739653637276325371754198406387637595749573857381738073765387a175a184a154a152a1a471a451)) = box27686_24_gram1000_run0 := by decide +kernel

private def box27686_24_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1000_run0.bind (run row27686Orientation.signs 2 0x82b6b285))).map Grid.toRows)
private def box27686_24_gram1000_run32 : Option (Grid 12) := box27686_24_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1000_run32_eq : (box27686_24_gram1000_run0.bind (run row27686Orientation.signs 2 0x82b6b285)) = box27686_24_gram1000_run32 := by decide +kernel

private theorem box27686_24_gram1000_run : box27686_24_gram999_left.bind (run row27686Orientation.signs 34 0x82b6b28586738273b2536372763287a186b996b86387b58686739653637276325371754198406387637595749573857381738073765387a175a184a154a152a1a471a451) = box27686_24_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x82b6b28586738273b2536372763287a186b996b86387b58686739653637276325371754198406387637595749573857381738073765387a175a184a154a152a1a471a451 box27686_24_gram1000_run0_eq (box27686_24_gram1000_run32_eq)

def box27686_24_gram1000 : Tree 12 := .close 34 0x82b6b28586738273b2536372763287a186b996b86387b58686739653637276325371754198406387637595749573857381738073765387a175a184a154a152a1a471a451
private theorem box27686_24_gram1000_checked : box27686_24_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram999_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1000_run (by decide +kernel)

private def box27686_24_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram999_right.bind (run row27686Orientation.signs 25 0x31203287218782b6b28586735263b253763287a16387b58686738573827352636372763263877632537163a8a68585a175a1))).map Grid.toRows)
private def box27686_24_gram1001_run0 : Option (Grid 12) := box27686_24_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1001_run0_eq : (box27686_24_gram999_right.bind (run row27686Orientation.signs 25 0x31203287218782b6b28586735263b253763287a16387b58686738573827352636372763263877632537163a8a68585a175a1)) = box27686_24_gram1001_run0 := by decide +kernel

private theorem box27686_24_gram1001_run : box27686_24_gram999_right.bind (run row27686Orientation.signs 25 0x31203287218782b6b28586735263b253763287a16387b58686738573827352636372763263877632537163a8a68585a175a1) = box27686_24_gram1001_run0 :=
  box27686_24_gram1001_run0_eq

def box27686_24_gram1001 : Tree 12 := .close 25 0x31203287218782b6b28586735263b253763287a16387b58686738573827352636372763263877632537163a8a68585a175a1
private theorem box27686_24_gram1001_checked : box27686_24_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram999_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1001_run (by decide +kernel)

def box27686_24_gram999 : Tree 12 := .split 42 0x4081854184908640321064a59783a65363729840213032107653637284a14081849021303210817321738073765387a184a1213063203210b3a884a7817321736072a4715471a371537140717541703121303210 1 10 (37951765890127) box27686_24_gram1000 box27686_24_gram1001
private theorem box27686_24_gram999_checked : box27686_24_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram997_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram999_run box27686_24_gram999_left_eq box27686_24_gram999_right_eq box27686_24_gram1000_checked box27686_24_gram1001_checked

def box27686_24_gram997 : Tree 12 := .split 9 0x84a7978398302173807387a1817387a17031 1 7 (-37951765890128) box27686_24_gram998 box27686_24_gram999
private theorem box27686_24_gram997_checked : box27686_24_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram997_run box27686_24_gram997_left_eq box27686_24_gram997_right_eq box27686_24_gram998_checked box27686_24_gram999_checked

def box27686_24_gram993 : Tree 12 := .split 2 0x75a1a471 3 7 (54727129396237) box27686_24_gram994 box27686_24_gram997
theorem box27686_24_gram993_checked : box27686_24_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram993_run box27686_24_gram993_left_eq box27686_24_gram993_right_eq box27686_24_gram994_checked box27686_24_gram997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
