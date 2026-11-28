module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3277_run : box27686_31_gram3276_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3276_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3276_left

private def box27686_31_gram3277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3276_left 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3277_left : Option (Grid 12) := box27686_31_gram3277_leftRows.map Grid.ofRows
private theorem box27686_31_gram3277_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3276_left 0 0 1 10 (131267027983804) false = box27686_31_gram3277_left := by decide +kernel

private def box27686_31_gram3277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3276_left 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3277_right : Option (Grid 12) := box27686_31_gram3277_rightRows.map Grid.ofRows
private theorem box27686_31_gram3277_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3276_left 0 0 1 10 (131267027983804) true = box27686_31_gram3277_right := by decide +kernel

private def box27686_31_gram3278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3277_left.bind (run row27686Orientation.signs 8 0xa051507353717051403143a775a1a471))).map Grid.toRows)
private def box27686_31_gram3278_run0 : Option (Grid 12) := box27686_31_gram3278_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3278_run0_eq : (box27686_31_gram3277_left.bind (run row27686Orientation.signs 8 0xa051507353717051403143a775a1a471)) = box27686_31_gram3278_run0 := by decide +kernel

private theorem box27686_31_gram3278_run : box27686_31_gram3277_left.bind (run row27686Orientation.signs 8 0xa051507353717051403143a775a1a471) = box27686_31_gram3278_run0 :=
  box27686_31_gram3278_run0_eq

private def box27686_31_gram3278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3278_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3278_left : Option (Grid 12) := box27686_31_gram3278_leftRows.map Grid.ofRows
private theorem box27686_31_gram3278_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3278_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3278_left := by decide +kernel

private def box27686_31_gram3278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3278_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3278_right : Option (Grid 12) := box27686_31_gram3278_rightRows.map Grid.ofRows
private theorem box27686_31_gram3278_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3278_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3278_right := by decide +kernel

private def box27686_31_gram3279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3278_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a098402130632060758493914380434351a05195415031403184a0327098408043547153714351705184a084a743a787a3a073807375a1a4715471a371327175317031))).map Grid.toRows)
private def box27686_31_gram3279_run0 : Option (Grid 12) := box27686_31_gram3279_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3279_run0_eq : (box27686_31_gram3278_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a098402130632060758493914380434351a05195415031403184a0327098408043547153714351705184a084a743a787a3a073807375a1a4715471a371327175317031)) = box27686_31_gram3279_run0 := by decide +kernel

private def box27686_31_gram3279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3279_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a09840))).map Grid.toRows)
private def box27686_31_gram3279_run32 : Option (Grid 12) := box27686_31_gram3279_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3279_run32_eq : (box27686_31_gram3279_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a09840)) = box27686_31_gram3279_run32 := by decide +kernel

private def box27686_31_gram3279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3279_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563758621762182a086b996b8967561759843))).map Grid.toRows)
private def box27686_31_gram3279_run64 : Option (Grid 12) := box27686_31_gram3279_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3279_run64_eq : (box27686_31_gram3279_run32.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563758621762182a086b996b8967561759843)) = box27686_31_gram3279_run64 := by decide +kernel

private theorem box27686_31_gram3279_run : box27686_31_gram3278_left.bind (run row27686Orientation.signs 78 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a098402130632060758493914380434351a05195415031403184a0327098408043547153714351705184a084a743a787a3a073807375a1a4715471a371327175317031) = box27686_31_gram3279_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a098402130632060758493914380434351a05195415031403184a0327098408043547153714351705184a084a743a787a3a073807375a1a4715471a371327175317031 box27686_31_gram3279_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a09840 box27686_31_gram3279_run32_eq (box27686_31_gram3279_run64_eq))

def box27686_31_gram3279 : Tree 12 := .close 78 0x63b996b8b39898b6967563758621762182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a5765380439571a62184a061a597538043a62184a095408043615252a1a2715271403184a098402130632060758493914380434351a05195415031403184a0327098408043547153714351705184a084a743a787a3a073807375a1a4715471a371327175317031
private theorem box27686_31_gram3279_checked : box27686_31_gram3279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3278_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3279_run (by decide +kernel)

private def box27686_31_gram3280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3278_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram3280_run0 : Option (Grid 12) := box27686_31_gram3280_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3280_run0_eq : (box27686_31_gram3278_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371)) = box27686_31_gram3280_run0 := by decide +kernel

private theorem box27686_31_gram3280_run : box27686_31_gram3278_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371) = box27686_31_gram3280_run0 :=
  box27686_31_gram3280_run0_eq

private def box27686_31_gram3280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3280_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3280_left : Option (Grid 12) := box27686_31_gram3280_leftRows.map Grid.ofRows
private theorem box27686_31_gram3280_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3280_run0 0 0 3 7 (98393156724221) false = box27686_31_gram3280_left := by decide +kernel

private def box27686_31_gram3280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3280_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3280_right : Option (Grid 12) := box27686_31_gram3280_rightRows.map Grid.ofRows
private theorem box27686_31_gram3280_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3280_run0 0 0 3 7 (98393156724221) true = box27686_31_gram3280_right := by decide +kernel

private def box27686_31_gram3281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3280_left.bind (run row27686Orientation.signs 18 0x63727653637276536372974198a0217380733270a94087a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram3281_run0 : Option (Grid 12) := box27686_31_gram3281_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3281_run0_eq : (box27686_31_gram3280_left.bind (run row27686Orientation.signs 18 0x63727653637276536372974198a0217380733270a94087a3a0739143a371537143717031)) = box27686_31_gram3281_run0 := by decide +kernel

private theorem box27686_31_gram3281_run : box27686_31_gram3280_left.bind (run row27686Orientation.signs 18 0x63727653637276536372974198a0217380733270a94087a3a0739143a371537143717031) = box27686_31_gram3281_run0 :=
  box27686_31_gram3281_run0_eq

private def box27686_31_gram3281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3281_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3281_left : Option (Grid 12) := box27686_31_gram3281_leftRows.map Grid.ofRows
private theorem box27686_31_gram3281_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3281_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3281_left := by decide +kernel

private def box27686_31_gram3281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3281_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3281_right : Option (Grid 12) := box27686_31_gram3281_rightRows.map Grid.ofRows
private theorem box27686_31_gram3281_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3281_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3281_right := by decide +kernel

private def box27686_31_gram3282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3281_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598438621762184a082a021a086b99675617582738073984387a19571a05197415031762184a0974061a5849381938073a6537653954391439043635295715371403121a043a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3282_run0 : Option (Grid 12) := box27686_31_gram3282_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3282_run0_eq : (box27686_31_gram3281_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598438621762184a082a021a086b99675617582738073984387a19571a05197415031762184a0974061a5849381938073a6537653954391439043635295715371403121a043a787a3a2735273a07375a154a1a471a371a051)) = box27686_31_gram3282_run0 := by decide +kernel

private def box27686_31_gram3282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3282_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637598438621762184a082a021a086b996756175827380739843))).map Grid.toRows)
private def box27686_31_gram3282_run32 : Option (Grid 12) := box27686_31_gram3282_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3282_run32_eq : (box27686_31_gram3282_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637598438621762184a082a021a086b996756175827380739843)) = box27686_31_gram3282_run32 := by decide +kernel

private theorem box27686_31_gram3282_run : box27686_31_gram3281_left.bind (run row27686Orientation.signs 50 0x63b996b8b39898b69675637598438621762184a082a021a086b99675617582738073984387a19571a05197415031762184a0974061a5849381938073a6537653954391439043635295715371403121a043a787a3a2735273a07375a154a1a471a371a051) = box27686_31_gram3282_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b69675637598438621762184a082a021a086b99675617582738073984387a19571a05197415031762184a0974061a5849381938073a6537653954391439043635295715371403121a043a787a3a2735273a07375a154a1a471a371a051 box27686_31_gram3282_run0_eq (box27686_31_gram3282_run32_eq)

def box27686_31_gram3282 : Tree 12 := .close 50 0x63b996b8b39898b69675637598438621762184a082a021a086b99675617582738073984387a19571a05197415031762184a0974061a5849381938073a6537653954391439043635295715371403121a043a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_31_gram3282_checked : box27686_31_gram3282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3281_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3282_run (by decide +kernel)

private def box27686_31_gram3283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3281_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a1a371))).map Grid.toRows)
private def box27686_31_gram3283_run0 : Option (Grid 12) := box27686_31_gram3283_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3283_run0_eq : (box27686_31_gram3281_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a1a371)) = box27686_31_gram3283_run0 := by decide +kernel

private def box27686_31_gram3283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3283_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598438621))).map Grid.toRows)
private def box27686_31_gram3283_run32 : Option (Grid 12) := box27686_31_gram3283_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3283_run32_eq : (box27686_31_gram3283_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598438621)) = box27686_31_gram3283_run32 := by decide +kernel

private theorem box27686_31_gram3283_run : box27686_31_gram3281_right.bind (run row27686Orientation.signs 38 0x86b996b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a1a371) = box27686_31_gram3283_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a1a371 box27686_31_gram3283_run0_eq (box27686_31_gram3283_run32_eq)

def box27686_31_gram3283 : Tree 12 := .close 38 0x86b996b898b6967598438621762184a086b99675617598439571a0519741762184a061a58493819382738073a653765395439143635295715371213043a732a787a35273a07375a154a1a371
private theorem box27686_31_gram3283_checked : box27686_31_gram3283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3281_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3283_run (by decide +kernel)

def box27686_31_gram3281 : Tree 12 := .split 18 0x63727653637276536372974198a0217380733270a94087a3a0739143a371537143717031 1 10 (125664754436259) box27686_31_gram3282 box27686_31_gram3283
private theorem box27686_31_gram3281_checked : box27686_31_gram3281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3280_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3281_run box27686_31_gram3281_left_eq box27686_31_gram3281_right_eq box27686_31_gram3282_checked box27686_31_gram3283_checked

private def box27686_31_gram3284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3280_right.bind (run row27686Orientation.signs 16 0x63727653637221305273914398a03270a940a073807353714371327197317031))).map Grid.toRows)
private def box27686_31_gram3284_run0 : Option (Grid 12) := box27686_31_gram3284_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3284_run0_eq : (box27686_31_gram3280_right.bind (run row27686Orientation.signs 16 0x63727653637221305273914398a03270a940a073807353714371327197317031)) = box27686_31_gram3284_run0 := by decide +kernel

private theorem box27686_31_gram3284_run : box27686_31_gram3280_right.bind (run row27686Orientation.signs 16 0x63727653637221305273914398a03270a940a073807353714371327197317031) = box27686_31_gram3284_run0 :=
  box27686_31_gram3284_run0_eq

private def box27686_31_gram3284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3284_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3284_left : Option (Grid 12) := box27686_31_gram3284_leftRows.map Grid.ofRows
private theorem box27686_31_gram3284_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3284_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3284_left := by decide +kernel

private def box27686_31_gram3284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3284_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3284_right : Option (Grid 12) := box27686_31_gram3284_rightRows.map Grid.ofRows
private theorem box27686_31_gram3284_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3284_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3284_right := by decide +kernel

private def box27686_31_gram3285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3284_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a086b996756175984380439571a05197415031762184a061a584938193807376539543914390436352957153714031a62143a787a35273615275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram3285_run0 : Option (Grid 12) := box27686_31_gram3285_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3285_run0_eq : (box27686_31_gram3284_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a086b996756175984380439571a05197415031762184a061a584938193807376539543914390436352957153714031a62143a787a35273615275a154a152a1a471a371a271a051)) = box27686_31_gram3285_run0 := by decide +kernel

private def box27686_31_gram3285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3285_run0.bind (run row27686Orientation.signs 10 0x409898b696758621762184a082a086b996756175))).map Grid.toRows)
private def box27686_31_gram3285_run32 : Option (Grid 12) := box27686_31_gram3285_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3285_run32_eq : (box27686_31_gram3285_run0.bind (run row27686Orientation.signs 10 0x409898b696758621762184a082a086b996756175)) = box27686_31_gram3285_run32 := by decide +kernel

private theorem box27686_31_gram3285_run : box27686_31_gram3284_left.bind (run row27686Orientation.signs 42 0x409898b696758621762184a082a086b996756175984380439571a05197415031762184a061a584938193807376539543914390436352957153714031a62143a787a35273615275a154a152a1a471a371a271a051) = box27686_31_gram3285_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696758621762184a082a086b996756175984380439571a05197415031762184a061a584938193807376539543914390436352957153714031a62143a787a35273615275a154a152a1a471a371a271a051 box27686_31_gram3285_run0_eq (box27686_31_gram3285_run32_eq)

def box27686_31_gram3285 : Tree 12 := .close 42 0x409898b696758621762184a082a086b996756175984380439571a05197415031762184a061a584938193807376539543914390436352957153714031a62143a787a35273615275a154a152a1a471a371a271a051
private theorem box27686_31_gram3285_checked : box27686_31_gram3285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3284_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3285_run (by decide +kernel)

private def box27686_31_gram3286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3284_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637598438621762184a082a0213086b99675617598439571a0515031762184a0327061a58493819380739753a653765395439143635252a195715371a27170514031213043a732a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram3286_run0 : Option (Grid 12) := box27686_31_gram3286_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3286_run0_eq : (box27686_31_gram3284_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637598438621762184a082a0213086b99675617598439571a0515031762184a0327061a58493819380739753a653765395439143635252a195715371a27170514031213043a732a787a35273a07375a154a1a471a371)) = box27686_31_gram3286_run0 := by decide +kernel

private def box27686_31_gram3286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3286_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b69675637598438621762184a082a0213086b9967561759843))).map Grid.toRows)
private def box27686_31_gram3286_run32 : Option (Grid 12) := box27686_31_gram3286_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3286_run32_eq : (box27686_31_gram3286_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b69675637598438621762184a082a0213086b9967561759843)) = box27686_31_gram3286_run32 := by decide +kernel

private theorem box27686_31_gram3286_run : box27686_31_gram3284_right.bind (run row27686Orientation.signs 47 0x63b8b39898b69675637598438621762184a082a0213086b99675617598439571a0515031762184a0327061a58493819380739753a653765395439143635252a195715371a27170514031213043a732a787a35273a07375a154a1a471a371) = box27686_31_gram3286_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b8b39898b69675637598438621762184a082a0213086b99675617598439571a0515031762184a0327061a58493819380739753a653765395439143635252a195715371a27170514031213043a732a787a35273a07375a154a1a471a371 box27686_31_gram3286_run0_eq (box27686_31_gram3286_run32_eq)

def box27686_31_gram3286 : Tree 12 := .close 47 0x63b8b39898b69675637598438621762184a082a0213086b99675617598439571a0515031762184a0327061a58493819380739753a653765395439143635252a195715371a27170514031213043a732a787a35273a07375a154a1a471a371
private theorem box27686_31_gram3286_checked : box27686_31_gram3286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3284_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3286_run (by decide +kernel)

def box27686_31_gram3284 : Tree 12 := .split 16 0x63727653637221305273914398a03270a940a073807353714371327197317031 1 10 (125664754436259) box27686_31_gram3285 box27686_31_gram3286
private theorem box27686_31_gram3284_checked : box27686_31_gram3284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3280_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3284_run box27686_31_gram3284_left_eq box27686_31_gram3284_right_eq box27686_31_gram3285_checked box27686_31_gram3286_checked

def box27686_31_gram3280 : Tree 12 := .split 4 0x87a375a1a471a371 3 7 (98393156724221) box27686_31_gram3281 box27686_31_gram3284
private theorem box27686_31_gram3280_checked : box27686_31_gram3280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3278_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3280_run box27686_31_gram3280_left_eq box27686_31_gram3280_right_eq box27686_31_gram3281_checked box27686_31_gram3284_checked

def box27686_31_gram3278 : Tree 12 := .split 8 0xa051507353717051403143a775a1a471 1 7 (-63048999460579) box27686_31_gram3279 box27686_31_gram3280
private theorem box27686_31_gram3278_checked : box27686_31_gram3278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3277_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3278_run box27686_31_gram3278_left_eq box27686_31_gram3278_right_eq box27686_31_gram3279_checked box27686_31_gram3280_checked

private def box27686_31_gram3287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3277_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_31_gram3287_run0 : Option (Grid 12) := box27686_31_gram3287_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3287_run0_eq : (box27686_31_gram3277_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_31_gram3287_run0 := by decide +kernel

private theorem box27686_31_gram3287_run : box27686_31_gram3277_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_31_gram3287_run0 :=
  box27686_31_gram3287_run0_eq

private def box27686_31_gram3287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3287_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3287_left : Option (Grid 12) := box27686_31_gram3287_leftRows.map Grid.ofRows
private theorem box27686_31_gram3287_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3287_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3287_left := by decide +kernel

private def box27686_31_gram3287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3287_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3287_right : Option (Grid 12) := box27686_31_gram3287_rightRows.map Grid.ofRows
private theorem box27686_31_gram3287_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3287_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3287_right := by decide +kernel

private def box27686_31_gram3288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3287_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a62161759143a271a451543140317621213043a79753765363526152a3514351a051327021306320607552735471537170515031327075a1a47153713271705175317031))).map Grid.toRows)
private def box27686_31_gram3288_run0 : Option (Grid 12) := box27686_31_gram3288_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3288_run0_eq : (box27686_31_gram3287_left.bind (run row27686Orientation.signs 32 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a62161759143a271a451543140317621213043a79753765363526152a3514351a051327021306320607552735471537170515031327075a1a47153713271705175317031)) = box27686_31_gram3288_run0 := by decide +kernel

private def box27686_31_gram3288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3288_run0.bind (run row27686Orientation.signs 18 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175))).map Grid.toRows)
private def box27686_31_gram3288_run32 : Option (Grid 12) := box27686_31_gram3288_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3288_run32_eq : (box27686_31_gram3288_run0.bind (run row27686Orientation.signs 18 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a6216175)) = box27686_31_gram3288_run32 := by decide +kernel

private theorem box27686_31_gram3288_run : box27686_31_gram3287_left.bind (run row27686Orientation.signs 50 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a62161759143a271a451543140317621213043a79753765363526152a3514351a051327021306320607552735471537170515031327075a1a47153713271705175317031) = box27686_31_gram3288_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a62161759143a271a451543140317621213043a79753765363526152a3514351a051327021306320607552735471537170515031327075a1a47153713271705175317031 box27686_31_gram3288_run0_eq (box27686_31_gram3288_run32_eq)

private def box27686_31_gram3288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3288_run32 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3288_left : Option (Grid 12) := box27686_31_gram3288_leftRows.map Grid.ofRows
private theorem box27686_31_gram3288_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3288_run32 0 0 3 7 (98393156724221) false = box27686_31_gram3288_left := by decide +kernel

private def box27686_31_gram3288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3288_run32 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3288_right : Option (Grid 12) := box27686_31_gram3288_rightRows.map Grid.ofRows
private theorem box27686_31_gram3288_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3288_run32 0 0 3 7 (98393156724221) true = box27686_31_gram3288_right := by decide +kernel

private def box27686_31_gram3289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3288_left.bind (run row27686Orientation.signs 32 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b943a761a5967584938193a073807395439143a6719571a271a451a35154314031762198a087a03270a9409740213043a761a5a0738073a6715371703176213270))).map Grid.toRows)
private def box27686_31_gram3289_run0 : Option (Grid 12) := box27686_31_gram3289_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3289_run0_eq : (box27686_31_gram3288_left.bind (run row27686Orientation.signs 32 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b943a761a5967584938193a073807395439143a6719571a271a451a35154314031762198a087a03270a9409740213043a761a5a0738073a6715371703176213270)) = box27686_31_gram3289_run0 := by decide +kernel

private def box27686_31_gram3289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3289_run0.bind (run row27686Orientation.signs 25 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b9))).map Grid.toRows)
private def box27686_31_gram3289_run32 : Option (Grid 12) := box27686_31_gram3289_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3289_run32_eq : (box27686_31_gram3289_run0.bind (run row27686Orientation.signs 25 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b9)) = box27686_31_gram3289_run32 := by decide +kernel

private theorem box27686_31_gram3289_run : box27686_31_gram3288_left.bind (run row27686Orientation.signs 57 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b943a761a5967584938193a073807395439143a6719571a271a451a35154314031762198a087a03270a9409740213043a761a5a0738073a6715371703176213270) = box27686_31_gram3289_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b943a761a5967584938193a073807395439143a6719571a271a451a35154314031762198a087a03270a9409740213043a761a5a0738073a6715371703176213270 box27686_31_gram3289_run0_eq (box27686_31_gram3289_run32_eq)

def box27686_31_gram3289 : Tree 12 := .close 57 0x817381628732826187a082a086b996b898b661a58193807398439143a6719671a27197418621762187a084a082a0213086b943a761a5967584938193a073807395439143a6719571a271a451a35154314031762198a087a03270a9409740213043a761a5a0738073a6715371703176213270
private theorem box27686_31_gram3289_checked : box27686_31_gram3289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3288_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3289_run (by decide +kernel)

private def box27686_31_gram3290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3288_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_31_gram3290_run0 : Option (Grid 12) := box27686_31_gram3290_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3290_run0_eq : (box27686_31_gram3288_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_31_gram3290_run0 := by decide +kernel

private theorem box27686_31_gram3290_run : box27686_31_gram3288_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_31_gram3290_run0 :=
  box27686_31_gram3290_run0_eq

def box27686_31_gram3290 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_31_gram3290_checked : box27686_31_gram3290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3288_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3290_run (by decide +kernel)

def box27686_31_gram3288 : Tree 12 := .split 50 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a671762161a5a62161759143a271a451543140317621213043a79753765363526152a3514351a051327021306320607552735471537170515031327075a1a47153713271705175317031 3 7 (98393156724221) box27686_31_gram3289 box27686_31_gram3290
private theorem box27686_31_gram3288_checked : box27686_31_gram3288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3287_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3288_run box27686_31_gram3288_left_eq box27686_31_gram3288_right_eq box27686_31_gram3289_checked box27686_31_gram3290_checked

private def box27686_31_gram3291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3287_right.bind (run row27686Orientation.signs 4 0x705175a1a4719731))).map Grid.toRows)
private def box27686_31_gram3291_run0 : Option (Grid 12) := box27686_31_gram3291_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3291_run0_eq : (box27686_31_gram3287_right.bind (run row27686Orientation.signs 4 0x705175a1a4719731)) = box27686_31_gram3291_run0 := by decide +kernel

private theorem box27686_31_gram3291_run : box27686_31_gram3287_right.bind (run row27686Orientation.signs 4 0x705175a1a4719731) = box27686_31_gram3291_run0 :=
  box27686_31_gram3291_run0_eq

private def box27686_31_gram3291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3291_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram3291_left : Option (Grid 12) := box27686_31_gram3291_leftRows.map Grid.ofRows
private theorem box27686_31_gram3291_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3291_run0 0 0 3 7 (98393156724221) false = box27686_31_gram3291_left := by decide +kernel

private def box27686_31_gram3291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3291_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram3291_right : Option (Grid 12) := box27686_31_gram3291_rightRows.map Grid.ofRows
private theorem box27686_31_gram3291_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3291_run0 0 0 3 7 (98393156724221) true = box27686_31_gram3291_right := by decide +kernel

private def box27686_31_gram3292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3291_left.bind (run row27686Orientation.signs 26 0x61a5a671762161756371762161757621765363526152213052739143637250314031327043a732a776536372a371537170313270))).map Grid.toRows)
private def box27686_31_gram3292_run0 : Option (Grid 12) := box27686_31_gram3292_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3292_run0_eq : (box27686_31_gram3291_left.bind (run row27686Orientation.signs 26 0x61a5a671762161756371762161757621765363526152213052739143637250314031327043a732a776536372a371537170313270)) = box27686_31_gram3292_run0 := by decide +kernel

private theorem box27686_31_gram3292_run : box27686_31_gram3291_left.bind (run row27686Orientation.signs 26 0x61a5a671762161756371762161757621765363526152213052739143637250314031327043a732a776536372a371537170313270) = box27686_31_gram3292_run0 :=
  box27686_31_gram3292_run0_eq

private def box27686_31_gram3292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3292_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3292_left : Option (Grid 12) := box27686_31_gram3292_leftRows.map Grid.ofRows
private theorem box27686_31_gram3292_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3292_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3292_left := by decide +kernel

private def box27686_31_gram3292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3292_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3292_right : Option (Grid 12) := box27686_31_gram3292_rightRows.map Grid.ofRows
private theorem box27686_31_gram3292_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3292_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3292_right := by decide +kernel

private def box27686_31_gram3293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3292_left.bind (run row27686Orientation.signs 32 0x98b698439671862184a0849086b996b898b661a596758193867382738073975395439143a6719571537140317621984084a743a761a5637587a380a375a154a182a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram3293_run0 : Option (Grid 12) := box27686_31_gram3293_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3293_run0_eq : (box27686_31_gram3292_left.bind (run row27686Orientation.signs 32 0x98b698439671862184a0849086b996b898b661a596758193867382738073975395439143a6719571537140317621984084a743a761a5637587a380a375a154a182a1a671a471a371a0517621)) = box27686_31_gram3293_run0 := by decide +kernel

private def box27686_31_gram3293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3293_run0.bind (run row27686Orientation.signs 6 0x98b698439671862184a08490))).map Grid.toRows)
private def box27686_31_gram3293_run32 : Option (Grid 12) := box27686_31_gram3293_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3293_run32_eq : (box27686_31_gram3293_run0.bind (run row27686Orientation.signs 6 0x98b698439671862184a08490)) = box27686_31_gram3293_run32 := by decide +kernel

private theorem box27686_31_gram3293_run : box27686_31_gram3292_left.bind (run row27686Orientation.signs 38 0x98b698439671862184a0849086b996b898b661a596758193867382738073975395439143a6719571537140317621984084a743a761a5637587a380a375a154a182a1a671a471a371a0517621) = box27686_31_gram3293_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b698439671862184a0849086b996b898b661a596758193867382738073975395439143a6719571537140317621984084a743a761a5637587a380a375a154a182a1a671a471a371a0517621 box27686_31_gram3293_run0_eq (box27686_31_gram3293_run32_eq)

def box27686_31_gram3293 : Tree 12 := .close 38 0x98b698439671862184a0849086b996b898b661a596758193867382738073975395439143a6719571537140317621984084a743a761a5637587a380a375a154a182a1a671a471a371a0517621
private theorem box27686_31_gram3293_checked : box27686_31_gram3293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3292_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3293_run (by decide +kernel)

private def box27686_31_gram3294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3292_right.bind (run row27686Orientation.signs 32 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675867382738073975395439143a6719571537170515431403176219840213084a743a732a761a5637587a3a073807387a175a154a182a1a671a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram3294_run0 : Option (Grid 12) := box27686_31_gram3294_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3294_run0_eq : (box27686_31_gram3292_right.bind (run row27686Orientation.signs 32 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675867382738073975395439143a6719571537170515431403176219840213084a743a732a761a5637587a3a073807387a175a154a182a1a671a471a371a0517621)) = box27686_31_gram3294_run0 := by decide +kernel

private def box27686_31_gram3294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3294_run0.bind (run row27686Orientation.signs 19 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675))).map Grid.toRows)
private def box27686_31_gram3294_run32 : Option (Grid 12) := box27686_31_gram3294_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3294_run32_eq : (box27686_31_gram3294_run0.bind (run row27686Orientation.signs 19 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675)) = box27686_31_gram3294_run32 := by decide +kernel

private theorem box27686_31_gram3294_run : box27686_31_gram3292_right.bind (run row27686Orientation.signs 51 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675867382738073975395439143a6719571537170515431403176219840213084a743a732a761a5637587a3a073807387a175a154a182a1a671a471a371a0517621) = box27686_31_gram3294_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675867382738073975395439143a6719571537170515431403176219840213084a743a732a761a5637587a3a073807387a175a154a182a1a671a471a371a0517621 box27686_31_gram3294_run0_eq (box27686_31_gram3294_run32_eq)

def box27686_31_gram3294 : Tree 12 := .close 51 0x409884a798b68761984086b996b898b696718621762198a084a0a940974086b998b661a59675867382738073975395439143a6719571537170515431403176219840213084a743a732a761a5637587a3a073807387a175a154a182a1a671a471a371a0517621
private theorem box27686_31_gram3294_checked : box27686_31_gram3294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3292_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3294_run (by decide +kernel)

def box27686_31_gram3292 : Tree 12 := .split 26 0x61a5a671762161756371762161757621765363526152213052739143637250314031327043a732a776536372a371537170313270 1 10 (136869301531349) box27686_31_gram3293 box27686_31_gram3294
private theorem box27686_31_gram3292_checked : box27686_31_gram3292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3291_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3292_run box27686_31_gram3292_left_eq box27686_31_gram3292_right_eq box27686_31_gram3293_checked box27686_31_gram3294_checked

private def box27686_31_gram3295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3291_right.bind (run row27686Orientation.signs 31 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a62161529571a27121305273914350314031327043a732a780736372a371637153717031))).map Grid.toRows)
private def box27686_31_gram3295_run0 : Option (Grid 12) := box27686_31_gram3295_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3295_run0_eq : (box27686_31_gram3291_right.bind (run row27686Orientation.signs 31 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a62161529571a27121305273914350314031327043a732a780736372a371637153717031)) = box27686_31_gram3295_run0 := by decide +kernel

private theorem box27686_31_gram3295_run : box27686_31_gram3291_right.bind (run row27686Orientation.signs 31 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a62161529571a27121305273914350314031327043a732a780736372a371637153717031) = box27686_31_gram3295_run0 :=
  box27686_31_gram3295_run0_eq

private def box27686_31_gram3295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3295_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3295_left : Option (Grid 12) := box27686_31_gram3295_leftRows.map Grid.ofRows
private theorem box27686_31_gram3295_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3295_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3295_left := by decide +kernel

private def box27686_31_gram3295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3295_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3295_right : Option (Grid 12) := box27686_31_gram3295_rightRows.map Grid.ofRows
private theorem box27686_31_gram3295_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3295_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3295_right := by decide +kernel

private def box27686_31_gram3296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3295_left.bind (run row27686Orientation.signs 32 0x108381a280a2a271826182a0213086b996b898b661a59675819386738073975395439143a67195715371543132a0984084a743a761a5637587a380a39753954375a154a1a671a471a371a271a0517621))).map Grid.toRows)
private def box27686_31_gram3296_run0 : Option (Grid 12) := box27686_31_gram3296_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3296_run0_eq : (box27686_31_gram3295_left.bind (run row27686Orientation.signs 32 0x108381a280a2a271826182a0213086b996b898b661a59675819386738073975395439143a67195715371543132a0984084a743a761a5637587a380a39753954375a154a1a671a471a371a271a0517621)) = box27686_31_gram3296_run0 := by decide +kernel

private def box27686_31_gram3296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3296_run0.bind (run row27686Orientation.signs 8 0x108381a280a2a271826182a0213086b9))).map Grid.toRows)
private def box27686_31_gram3296_run32 : Option (Grid 12) := box27686_31_gram3296_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3296_run32_eq : (box27686_31_gram3296_run0.bind (run row27686Orientation.signs 8 0x108381a280a2a271826182a0213086b9)) = box27686_31_gram3296_run32 := by decide +kernel

private theorem box27686_31_gram3296_run : box27686_31_gram3295_left.bind (run row27686Orientation.signs 40 0x108381a280a2a271826182a0213086b996b898b661a59675819386738073975395439143a67195715371543132a0984084a743a761a5637587a380a39753954375a154a1a671a471a371a271a0517621) = box27686_31_gram3296_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x108381a280a2a271826182a0213086b996b898b661a59675819386738073975395439143a67195715371543132a0984084a743a761a5637587a380a39753954375a154a1a671a471a371a271a0517621 box27686_31_gram3296_run0_eq (box27686_31_gram3296_run32_eq)

def box27686_31_gram3296 : Tree 12 := .close 40 0x108381a280a2a271826182a0213086b996b898b661a59675819386738073975395439143a67195715371543132a0984084a743a761a5637587a380a39753954375a154a1a671a471a371a271a0517621
private theorem box27686_31_gram3296_checked : box27686_31_gram3296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3295_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3296_run (by decide +kernel)

private def box27686_31_gram3297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3295_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b593867382738073975395439143a67195715371a271705154314031a6217621632198a032a0a940213043a732a7b3a661a5637587a39753954375a154a1a671a471a371a271a051a6217621))).map Grid.toRows)
private def box27686_31_gram3297_run0 : Option (Grid 12) := box27686_31_gram3297_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3297_run0_eq : (box27686_31_gram3295_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b593867382738073975395439143a67195715371a271705154314031a6217621632198a032a0a940213043a732a7b3a661a5637587a39753954375a154a1a671a471a371a271a051a6217621)) = box27686_31_gram3297_run0 := by decide +kernel

private def box27686_31_gram3297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3297_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b59386738273807397539543))).map Grid.toRows)
private def box27686_31_gram3297_run32 : Option (Grid 12) := box27686_31_gram3297_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3297_run32_eq : (box27686_31_gram3297_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b59386738273807397539543)) = box27686_31_gram3297_run32 := by decide +kernel

private def box27686_31_gram3297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3297_run32.bind (run row27686Orientation.signs 6 0x63b996b8b3a898b6b3a66375))).map Grid.toRows)
private def box27686_31_gram3297_run64 : Option (Grid 12) := box27686_31_gram3297_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3297_run64_eq : (box27686_31_gram3297_run32.bind (run row27686Orientation.signs 6 0x63b996b8b3a898b6b3a66375)) = box27686_31_gram3297_run64 := by decide +kernel

private theorem box27686_31_gram3297_run : box27686_31_gram3295_right.bind (run row27686Orientation.signs 70 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b593867382738073975395439143a67195715371a271705154314031a6217621632198a032a0a940213043a732a7b3a661a5637587a39753954375a154a1a671a471a371a271a051a6217621) = box27686_31_gram3297_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b593867382738073975395439143a67195715371a271705154314031a6217621632198a032a0a940213043a732a7b3a661a5637587a39753954375a154a1a671a471a371a271a051a6217621 box27686_31_gram3297_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b59386738273807397539543 box27686_31_gram3297_run32_eq (box27686_31_gram3297_run64_eq))

def box27686_31_gram3297 : Tree 12 := .close 70 0x63b996b8b3a898b6b3a66375ba65b593a372a67196719571a271a351a62186217621632198a082a032a0a94097409540213086b998b6b3a661a596756375ba65b593867382738073975395439143a67195715371a271705154314031a6217621632198a032a0a940213043a732a7b3a661a5637587a39753954375a154a1a671a471a371a271a051a6217621
private theorem box27686_31_gram3297_checked : box27686_31_gram3297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3295_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3297_run (by decide +kernel)

def box27686_31_gram3295 : Tree 12 := .split 31 0x61a5a671762161a5a671762161a5a671762161a5a671762161a5a62161529571a27121305273914350314031327043a732a780736372a371637153717031 1 10 (136869301531349) box27686_31_gram3296 box27686_31_gram3297
private theorem box27686_31_gram3295_checked : box27686_31_gram3295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3291_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3295_run box27686_31_gram3295_left_eq box27686_31_gram3295_right_eq box27686_31_gram3296_checked box27686_31_gram3297_checked

def box27686_31_gram3291 : Tree 12 := .split 4 0x705175a1a4719731 3 7 (98393156724221) box27686_31_gram3292 box27686_31_gram3295
private theorem box27686_31_gram3291_checked : box27686_31_gram3291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3287_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3291_run box27686_31_gram3291_left_eq box27686_31_gram3291_right_eq box27686_31_gram3292_checked box27686_31_gram3295_checked

def box27686_31_gram3287 : Tree 12 := .split 3 0x5073705175a1 1 7 (-63048999460579) box27686_31_gram3288 box27686_31_gram3291
private theorem box27686_31_gram3287_checked : box27686_31_gram3287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3277_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3287_run box27686_31_gram3287_left_eq box27686_31_gram3287_right_eq box27686_31_gram3288_checked box27686_31_gram3291_checked

def box27686_31_gram3277 : Tree 12 := .split 0 0x0 1 10 (131267027983804) box27686_31_gram3278 box27686_31_gram3287
theorem box27686_31_gram3277_checked : box27686_31_gram3277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3276_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3277_run box27686_31_gram3277_left_eq box27686_31_gram3277_right_eq box27686_31_gram3278_checked box27686_31_gram3287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
