module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1331_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371))).map Grid.toRows)
private def box27686_23_gram1332_run0 : Option (Grid 12) := box27686_23_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1332_run0_eq : (box27686_23_gram1331_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371)) = box27686_23_gram1332_run0 := by decide +kernel

private theorem box27686_23_gram1332_run : box27686_23_gram1331_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371) = box27686_23_gram1332_run0 :=
  box27686_23_gram1332_run0_eq

private def box27686_23_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1332_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1332_left : Option (Grid 12) := box27686_23_gram1332_leftRows.map Grid.ofRows
private theorem box27686_23_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1332_run0 0 0 1 10 (105745263104631) false = box27686_23_gram1332_left := by decide +kernel

private def box27686_23_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1332_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1332_right : Option (Grid 12) := box27686_23_gram1332_rightRows.map Grid.ofRows
private theorem box27686_23_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1332_run0 0 0 1 10 (105745263104631) true = box27686_23_gram1332_right := by decide +kernel

private def box27686_23_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1332_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1333_run0 : Option (Grid 12) := box27686_23_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1333_run0_eq : (box27686_23_gram1332_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371)) = box27686_23_gram1333_run0 := by decide +kernel

private theorem box27686_23_gram1333_run : box27686_23_gram1332_left.bind (run row27686Orientation.signs 9 0x84a0403143a7a073807387a175a1a471a371) = box27686_23_gram1333_run0 :=
  box27686_23_gram1333_run0_eq

private def box27686_23_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1333_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1333_left : Option (Grid 12) := box27686_23_gram1333_leftRows.map Grid.ofRows
private theorem box27686_23_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1333_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1333_left := by decide +kernel

private def box27686_23_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1333_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1333_right : Option (Grid 12) := box27686_23_gram1333_rightRows.map Grid.ofRows
private theorem box27686_23_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1333_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1333_right := by decide +kernel

private def box27686_23_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1333_left.bind (run row27686Orientation.signs 24 0x637276536372b083b39898408073765387a184a084938193914340313270984043a7a07380736372a072a37143717031))).map Grid.toRows)
private def box27686_23_gram1334_run0 : Option (Grid 12) := box27686_23_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1334_run0_eq : (box27686_23_gram1333_left.bind (run row27686Orientation.signs 24 0x637276536372b083b39898408073765387a184a084938193914340313270984043a7a07380736372a072a37143717031)) = box27686_23_gram1334_run0 := by decide +kernel

private theorem box27686_23_gram1334_run : box27686_23_gram1333_left.bind (run row27686Orientation.signs 24 0x637276536372b083b39898408073765387a184a084938193914340313270984043a7a07380736372a072a37143717031) = box27686_23_gram1334_run0 :=
  box27686_23_gram1334_run0_eq

private def box27686_23_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1334_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1334_left : Option (Grid 12) := box27686_23_gram1334_leftRows.map Grid.ofRows
private theorem box27686_23_gram1334_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1334_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1334_left := by decide +kernel

private def box27686_23_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1334_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1334_right : Option (Grid 12) := box27686_23_gram1334_rightRows.map Grid.ofRows
private theorem box27686_23_gram1334_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1334_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1334_right := by decide +kernel

private def box27686_23_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1334_left.bind (run row27686Orientation.signs 32 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a18571547153719731403184a092a042a03270a94042a787a384938193a9839783a273527381732173a073807391439043a072607287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1335_run0 : Option (Grid 12) := box27686_23_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1335_run0_eq : (box27686_23_gram1334_left.bind (run row27686Orientation.signs 32 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a18571547153719731403184a092a042a03270a94042a787a384938193a9839783a273527381732173a073807391439043a072607287a175a1a471a3716371537143717031)) = box27686_23_gram1335_run0 := by decide +kernel

private def box27686_23_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1335_run0.bind (run row27686Orientation.signs 26 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a185715471))).map Grid.toRows)
private def box27686_23_gram1335_run32 : Option (Grid 12) := box27686_23_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1335_run32_eq : (box27686_23_gram1335_run0.bind (run row27686Orientation.signs 26 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a185715471)) = box27686_23_gram1335_run32 := by decide +kernel

private theorem box27686_23_gram1335_run : box27686_23_gram1334_left.bind (run row27686Orientation.signs 58 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a18571547153719731403184a092a042a03270a94042a787a384938193a9839783a273527381732173a073807391439043a072607287a175a1a471a3716371537143717031) = box27686_23_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a18571547153719731403184a092a042a03270a94042a787a384938193a9839783a273527381732173a073807391439043a072607287a175a1a471a3716371537143717031 box27686_23_gram1335_run0_eq (box27686_23_gram1335_run32_eq)

def box27686_23_gram1335 : Tree 12 := .close 58 0x84626471427182618621762182a0648086b960a996b864a561a5a6858673857382738073a653984376929672635287a18571547153719731403184a092a042a03270a94042a787a384938193a9839783a273527381732173a073807391439043a072607287a175a1a471a3716371537143717031
private theorem box27686_23_gram1335_checked : box27686_23_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1334_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1335_run (by decide +kernel)

private def box27686_23_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1334_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b7818571537195419731403184a092a0b1a03270a940b740b398b098b18487a384938193a983a2735273a073807398439143a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1336_run0 : Option (Grid 12) := box27686_23_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1336_run0_eq : (box27686_23_gram1334_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b7818571537195419731403184a092a0b1a03270a940b740b398b098b18487a384938193a983a2735273a073807398439143a07275a1a4715471a371537143717031)) = box27686_23_gram1336_run0 := by decide +kernel

private def box27686_23_gram1336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1336_run0.bind (run row27686Orientation.signs 28 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b781))).map Grid.toRows)
private def box27686_23_gram1336_run32 : Option (Grid 12) := box27686_23_gram1336_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1336_run32_eq : (box27686_23_gram1336_run0.bind (run row27686Orientation.signs 28 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b781)) = box27686_23_gram1336_run32 := by decide +kernel

private theorem box27686_23_gram1336_run : box27686_23_gram1334_right.bind (run row27686Orientation.signs 60 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b7818571537195419731403184a092a0b1a03270a940b740b398b098b18487a384938193a983a2735273a073807398439143a07275a1a4715471a371537143717031) = box27686_23_gram1336_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b7818571537195419731403184a092a0b1a03270a940b740b398b098b18487a384938193a983a2735273a073807398439143a07275a1a4715471a371537143717031 box27686_23_gram1336_run0_eq (box27686_23_gram1336_run32_eq)

def box27686_23_gram1336 : Tree 12 := .close 60 0x81b6b17686756175b7928541762192a0a94086b996b8b297b19796a586a561a59783b183a27381732173a65398439043b792635287a1b7818571537195419731403184a092a0b1a03270a940b740b398b098b18487a384938193a983a2735273a073807398439143a07275a1a4715471a371537143717031
private theorem box27686_23_gram1336_checked : box27686_23_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1334_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1336_run (by decide +kernel)

def box27686_23_gram1334 : Tree 12 := .split 24 0x637276536372b083b39898408073765387a184a084938193914340313270984043a7a07380736372a072a37143717031 1 7 (-43121131988642) box27686_23_gram1335 box27686_23_gram1336
private theorem box27686_23_gram1334_checked : box27686_23_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1333_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1334_run box27686_23_gram1334_left_eq box27686_23_gram1334_right_eq box27686_23_gram1335_checked box27686_23_gram1336_checked

private def box27686_23_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1333_right.bind (run row27686Orientation.signs 21 0x7653637276536372b083765364726372b39898408493403184a032709840a0738073a371537143717031))).map Grid.toRows)
private def box27686_23_gram1337_run0 : Option (Grid 12) := box27686_23_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1337_run0_eq : (box27686_23_gram1333_right.bind (run row27686Orientation.signs 21 0x7653637276536372b083765364726372b39898408493403184a032709840a0738073a371537143717031)) = box27686_23_gram1337_run0 := by decide +kernel

private theorem box27686_23_gram1337_run : box27686_23_gram1333_right.bind (run row27686Orientation.signs 21 0x7653637276536372b083765364726372b39898408493403184a032709840a0738073a371537143717031) = box27686_23_gram1337_run0 :=
  box27686_23_gram1337_run0_eq

private def box27686_23_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1337_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1337_left : Option (Grid 12) := box27686_23_gram1337_leftRows.map Grid.ofRows
private theorem box27686_23_gram1337_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1337_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1337_left := by decide +kernel

private def box27686_23_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1337_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1337_right : Option (Grid 12) := box27686_23_gram1337_rightRows.map Grid.ofRows
private theorem box27686_23_gram1337_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1337_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1337_right := by decide +kernel

private def box27686_23_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1337_left.bind (run row27686Orientation.signs 32 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a092a082a021a0b18063703270a940b740b098b1938193a9839783a27352732173a0738073765398439143a072607287a175a1a4718471a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1338_run0 : Option (Grid 12) := box27686_23_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1338_run0_eq : (box27686_23_gram1337_left.bind (run row27686Orientation.signs 32 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a092a082a021a0b18063703270a940b740b098b1938193a9839783a27352732173a0738073765398439143a072607287a175a1a4718471a3715371437132717031)) = box27686_23_gram1338_run0 := by decide +kernel

private def box27686_23_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1338_run0.bind (run row27686Orientation.signs 32 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a0))).map Grid.toRows)
private def box27686_23_gram1338_run32 : Option (Grid 12) := box27686_23_gram1338_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1338_run32_eq : (box27686_23_gram1338_run0.bind (run row27686Orientation.signs 32 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a0)) = box27686_23_gram1338_run32 := by decide +kernel

private def box27686_23_gram1338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1338_run32.bind (run row27686Orientation.signs 3 0xb176b7956175))).map Grid.toRows)
private def box27686_23_gram1338_run64 : Option (Grid 12) := box27686_23_gram1338_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1338_run64_eq : (box27686_23_gram1338_run32.bind (run row27686Orientation.signs 3 0xb176b7956175)) = box27686_23_gram1338_run64 := by decide +kernel

private theorem box27686_23_gram1338_run : box27686_23_gram1337_left.bind (run row27686Orientation.signs 67 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a092a082a021a0b18063703270a940b740b098b1938193a9839783a27352732173a0738073765398439143a072607287a175a1a4718471a3715371437132717031) = box27686_23_gram1338_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a092a082a021a0b18063703270a940b740b098b1938193a9839783a27352732173a0738073765398439143a072607287a175a1a4718471a3715371437132717031 box27686_23_gram1338_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a0 box27686_23_gram1338_run32_eq (box27686_23_gram1338_run64_eq))

def box27686_23_gram1338 : Tree 12 := .close 67 0xb176b7956175b753b792b562b28195719731762192a0b398b198b297b19761a5917497838273527381732173a65398439043b792635287a1b7815371a27197318731403184a092a082a021a0b18063703270a940b740b098b1938193a9839783a27352732173a0738073765398439143a072607287a175a1a4718471a3715371437132717031
private theorem box27686_23_gram1338_checked : box27686_23_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1337_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1338_run (by decide +kernel)

private def box27686_23_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1337_right.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a096b861a521738073a6539843635287a154715371403184a0637032708640849381935273a0737653645391436372a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1339_run0 : Option (Grid 12) := box27686_23_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1339_run0_eq : (box27686_23_gram1337_right.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a096b861a521738073a6539843635287a154715371403184a0637032708640849381935273a0737653645391436372a072607275a1a4715471a3716371537143717031)) = box27686_23_gram1339_run0 := by decide +kernel

private def box27686_23_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1339_run0.bind (run row27686Orientation.signs 12 0x98b696758675978397539843857195418541762184a096b8))).map Grid.toRows)
private def box27686_23_gram1339_run32 : Option (Grid 12) := box27686_23_gram1339_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1339_run32_eq : (box27686_23_gram1339_run0.bind (run row27686Orientation.signs 12 0x98b696758675978397539843857195418541762184a096b8)) = box27686_23_gram1339_run32 := by decide +kernel

private theorem box27686_23_gram1339_run : box27686_23_gram1337_right.bind (run row27686Orientation.signs 44 0x98b696758675978397539843857195418541762184a096b861a521738073a6539843635287a154715371403184a0637032708640849381935273a0737653645391436372a072607275a1a4715471a3716371537143717031) = box27686_23_gram1339_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696758675978397539843857195418541762184a096b861a521738073a6539843635287a154715371403184a0637032708640849381935273a0737653645391436372a072607275a1a4715471a3716371537143717031 box27686_23_gram1339_run0_eq (box27686_23_gram1339_run32_eq)

def box27686_23_gram1339 : Tree 12 := .close 44 0x98b696758675978397539843857195418541762184a096b861a521738073a6539843635287a154715371403184a0637032708640849381935273a0737653645391436372a072607275a1a4715471a3716371537143717031
private theorem box27686_23_gram1339_checked : box27686_23_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1337_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1339_run (by decide +kernel)

def box27686_23_gram1337 : Tree 12 := .split 21 0x7653637276536372b083765364726372b39898408493403184a032709840a0738073a371537143717031 1 7 (-43121131988642) box27686_23_gram1338 box27686_23_gram1339
private theorem box27686_23_gram1337_checked : box27686_23_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1333_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1337_run box27686_23_gram1337_left_eq box27686_23_gram1337_right_eq box27686_23_gram1338_checked box27686_23_gram1339_checked

def box27686_23_gram1333 : Tree 12 := .split 9 0x84a0403143a7a073807387a175a1a471a371 3 7 (95777438773705) box27686_23_gram1334 box27686_23_gram1337
private theorem box27686_23_gram1333_checked : box27686_23_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1332_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1333_run box27686_23_gram1333_left_eq box27686_23_gram1333_right_eq box27686_23_gram1334_checked box27686_23_gram1337_checked

private def box27686_23_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1332_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram1340_run0 : Option (Grid 12) := box27686_23_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1340_run0_eq : (box27686_23_gram1332_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram1340_run0 := by decide +kernel

private theorem box27686_23_gram1340_run : box27686_23_gram1332_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram1340_run0 :=
  box27686_23_gram1340_run0_eq

private def box27686_23_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1340_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1340_left : Option (Grid 12) := box27686_23_gram1340_leftRows.map Grid.ofRows
private theorem box27686_23_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1340_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1340_left := by decide +kernel

private def box27686_23_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1340_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1340_right : Option (Grid 12) := box27686_23_gram1340_rightRows.map Grid.ofRows
private theorem box27686_23_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1340_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1340_right := by decide +kernel

private def box27686_23_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1340_left.bind (run row27686Orientation.signs 7 0x637276536372327043a753717031))).map Grid.toRows)
private def box27686_23_gram1341_run0 : Option (Grid 12) := box27686_23_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1341_run0_eq : (box27686_23_gram1340_left.bind (run row27686Orientation.signs 7 0x637276536372327043a753717031)) = box27686_23_gram1341_run0 := by decide +kernel

private theorem box27686_23_gram1341_run : box27686_23_gram1340_left.bind (run row27686Orientation.signs 7 0x637276536372327043a753717031) = box27686_23_gram1341_run0 :=
  box27686_23_gram1341_run0_eq

private def box27686_23_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1341_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1341_left : Option (Grid 12) := box27686_23_gram1341_leftRows.map Grid.ofRows
private theorem box27686_23_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1341_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1341_left := by decide +kernel

private def box27686_23_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1341_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1341_right : Option (Grid 12) := box27686_23_gram1341_rightRows.map Grid.ofRows
private theorem box27686_23_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1341_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1341_right := by decide +kernel

private def box27686_23_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1341_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857398438571954197318621762184a082a061a5819321738073a6539143635254715371403198a03270a94043a787a3a2735273a073807375a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1342_run0 : Option (Grid 12) := box27686_23_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1342_run0_eq : (box27686_23_gram1341_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857398438571954197318621762184a082a061a5819321738073a6539143635254715371403198a03270a94043a787a3a2735273a073807375a1a471a371537143717031)) = box27686_23_gram1342_run0 := by decide +kernel

private def box27686_23_gram1342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1342_run0.bind (run row27686Orientation.signs 6 0x98b696758675978385739843))).map Grid.toRows)
private def box27686_23_gram1342_run32 : Option (Grid 12) := box27686_23_gram1342_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1342_run32_eq : (box27686_23_gram1342_run0.bind (run row27686Orientation.signs 6 0x98b696758675978385739843)) = box27686_23_gram1342_run32 := by decide +kernel

private theorem box27686_23_gram1342_run : box27686_23_gram1341_left.bind (run row27686Orientation.signs 38 0x98b6967586759783857398438571954197318621762184a082a061a5819321738073a6539143635254715371403198a03270a94043a787a3a2735273a073807375a1a471a371537143717031) = box27686_23_gram1342_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967586759783857398438571954197318621762184a082a061a5819321738073a6539143635254715371403198a03270a94043a787a3a2735273a073807375a1a471a371537143717031 box27686_23_gram1342_run0_eq (box27686_23_gram1342_run32_eq)

def box27686_23_gram1342 : Tree 12 := .close 38 0x98b6967586759783857398438571954197318621762184a082a061a5819321738073a6539143635254715371403198a03270a94043a787a3a2735273a073807375a1a471a371537143717031
private theorem box27686_23_gram1342_checked : box27686_23_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1341_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1342_run (by decide +kernel)

private def box27686_23_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1341_right.bind (run row27686Orientation.signs 32 0x409898b696758675984386718571954185419731762184a021a761a5849381939783a27321738073a65363525371403198a03270a94087a35273a07380739143a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1343_run0 : Option (Grid 12) := box27686_23_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1343_run0_eq : (box27686_23_gram1341_right.bind (run row27686Orientation.signs 32 0x409898b696758675984386718571954185419731762184a021a761a5849381939783a27321738073a65363525371403198a03270a94087a35273a07380739143a07275a1a4715471a371537143717031)) = box27686_23_gram1343_run0 := by decide +kernel

private def box27686_23_gram1343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1343_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759843867185719541))).map Grid.toRows)
private def box27686_23_gram1343_run32 : Option (Grid 12) := box27686_23_gram1343_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1343_run32_eq : (box27686_23_gram1343_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759843867185719541)) = box27686_23_gram1343_run32 := by decide +kernel

private theorem box27686_23_gram1343_run : box27686_23_gram1341_right.bind (run row27686Orientation.signs 40 0x409898b696758675984386718571954185419731762184a021a761a5849381939783a27321738073a65363525371403198a03270a94087a35273a07380739143a07275a1a4715471a371537143717031) = box27686_23_gram1343_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b696758675984386718571954185419731762184a021a761a5849381939783a27321738073a65363525371403198a03270a94087a35273a07380739143a07275a1a4715471a371537143717031 box27686_23_gram1343_run0_eq (box27686_23_gram1343_run32_eq)

def box27686_23_gram1343 : Tree 12 := .close 40 0x409898b696758675984386718571954185419731762184a021a761a5849381939783a27321738073a65363525371403198a03270a94087a35273a07380739143a07275a1a4715471a371537143717031
private theorem box27686_23_gram1343_checked : box27686_23_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1341_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1343_run (by decide +kernel)

def box27686_23_gram1341 : Tree 12 := .split 7 0x637276536372327043a753717031 1 7 (-43121131988642) box27686_23_gram1342 box27686_23_gram1343
private theorem box27686_23_gram1341_checked : box27686_23_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1340_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1341_run box27686_23_gram1341_left_eq box27686_23_gram1341_right_eq box27686_23_gram1342_checked box27686_23_gram1343_checked

private def box27686_23_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1340_right.bind (run row27686Orientation.signs 14 0x6372984076536372403184a0327043a732a7a0738073a37153717031))).map Grid.toRows)
private def box27686_23_gram1344_run0 : Option (Grid 12) := box27686_23_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1344_run0_eq : (box27686_23_gram1340_right.bind (run row27686Orientation.signs 14 0x6372984076536372403184a0327043a732a7a0738073a37153717031)) = box27686_23_gram1344_run0 := by decide +kernel

private theorem box27686_23_gram1344_run : box27686_23_gram1340_right.bind (run row27686Orientation.signs 14 0x6372984076536372403184a0327043a732a7a0738073a37153717031) = box27686_23_gram1344_run0 :=
  box27686_23_gram1344_run0_eq

private def box27686_23_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1344_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1344_left : Option (Grid 12) := box27686_23_gram1344_leftRows.map Grid.ofRows
private theorem box27686_23_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1344_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1344_left := by decide +kernel

private def box27686_23_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1344_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1344_right : Option (Grid 12) := box27686_23_gram1344_rightRows.map Grid.ofRows
private theorem box27686_23_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1344_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1344_right := by decide +kernel

private def box27686_23_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1344_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978386738573984363529571857197419541762184a0217380739143769296726372615287a1547153719731403192a021a03270a94043a732a78193a983a27352732173a0739143a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1345_run0 : Option (Grid 12) := box27686_23_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1345_run0_eq : (box27686_23_gram1344_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978386738573984363529571857197419541762184a0217380739143769296726372615287a1547153719731403192a021a03270a94043a732a78193a983a27352732173a0739143a07275a1a471a3716371537143717031)) = box27686_23_gram1345_run0 := by decide +kernel

private def box27686_23_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1345_run0.bind (run row27686Orientation.signs 16 0x86b996b896758675978386738573984363529571857197419541762184a02173))).map Grid.toRows)
private def box27686_23_gram1345_run32 : Option (Grid 12) := box27686_23_gram1345_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1345_run32_eq : (box27686_23_gram1345_run0.bind (run row27686Orientation.signs 16 0x86b996b896758675978386738573984363529571857197419541762184a02173)) = box27686_23_gram1345_run32 := by decide +kernel

private theorem box27686_23_gram1345_run : box27686_23_gram1344_left.bind (run row27686Orientation.signs 48 0x86b996b896758675978386738573984363529571857197419541762184a0217380739143769296726372615287a1547153719731403192a021a03270a94043a732a78193a983a27352732173a0739143a07275a1a471a3716371537143717031) = box27686_23_gram1345_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b896758675978386738573984363529571857197419541762184a0217380739143769296726372615287a1547153719731403192a021a03270a94043a732a78193a983a27352732173a0739143a07275a1a471a3716371537143717031 box27686_23_gram1345_run0_eq (box27686_23_gram1345_run32_eq)

def box27686_23_gram1345 : Tree 12 := .close 48 0x86b996b896758675978386738573984363529571857197419541762184a0217380739143769296726372615287a1547153719731403192a021a03270a94043a732a78193a983a27352732173a0739143a07275a1a471a3716371537143717031
private theorem box27686_23_gram1345_checked : box27686_23_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1344_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1345_run (by decide +kernel)

private def box27686_23_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1344_right.bind (run row27686Orientation.signs 32 0x90a898b69675867585719541854197318621762182a0a94021a761a5849381939783a27321738073a653914390436352547153714031327043a732a787a35273a073a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1346_run0 : Option (Grid 12) := box27686_23_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1346_run0_eq : (box27686_23_gram1344_right.bind (run row27686Orientation.signs 32 0x90a898b69675867585719541854197318621762182a0a94021a761a5849381939783a27321738073a653914390436352547153714031327043a732a787a35273a073a07275a1a471a371537143717031)) = box27686_23_gram1346_run0 := by decide +kernel

private def box27686_23_gram1346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1346_run0.bind (run row27686Orientation.signs 8 0x90a898b6967586758571954185419731))).map Grid.toRows)
private def box27686_23_gram1346_run32 : Option (Grid 12) := box27686_23_gram1346_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1346_run32_eq : (box27686_23_gram1346_run0.bind (run row27686Orientation.signs 8 0x90a898b6967586758571954185419731)) = box27686_23_gram1346_run32 := by decide +kernel

private theorem box27686_23_gram1346_run : box27686_23_gram1344_right.bind (run row27686Orientation.signs 40 0x90a898b69675867585719541854197318621762182a0a94021a761a5849381939783a27321738073a653914390436352547153714031327043a732a787a35273a073a07275a1a471a371537143717031) = box27686_23_gram1346_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x90a898b69675867585719541854197318621762182a0a94021a761a5849381939783a27321738073a653914390436352547153714031327043a732a787a35273a073a07275a1a471a371537143717031 box27686_23_gram1346_run0_eq (box27686_23_gram1346_run32_eq)

def box27686_23_gram1346 : Tree 12 := .close 40 0x90a898b69675867585719541854197318621762182a0a94021a761a5849381939783a27321738073a653914390436352547153714031327043a732a787a35273a073a07275a1a471a371537143717031
private theorem box27686_23_gram1346_checked : box27686_23_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1344_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1346_run (by decide +kernel)

def box27686_23_gram1344 : Tree 12 := .split 14 0x6372984076536372403184a0327043a732a7a0738073a37153717031 1 7 (-43121131988642) box27686_23_gram1345 box27686_23_gram1346
private theorem box27686_23_gram1344_checked : box27686_23_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1344_run box27686_23_gram1344_left_eq box27686_23_gram1344_right_eq box27686_23_gram1345_checked box27686_23_gram1346_checked

def box27686_23_gram1340 : Tree 12 := .split 1 0x75a1 3 7 (95777438773705) box27686_23_gram1341 box27686_23_gram1344
private theorem box27686_23_gram1340_checked : box27686_23_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1332_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1340_run box27686_23_gram1340_left_eq box27686_23_gram1340_right_eq box27686_23_gram1341_checked box27686_23_gram1344_checked

def box27686_23_gram1332 : Tree 12 := .split 4 0x84a787a3a471a371 1 10 (105745263104631) box27686_23_gram1333 box27686_23_gram1340
theorem box27686_23_gram1332_checked : box27686_23_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1331_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1332_run box27686_23_gram1332_left_eq box27686_23_gram1332_right_eq box27686_23_gram1333_checked box27686_23_gram1340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
