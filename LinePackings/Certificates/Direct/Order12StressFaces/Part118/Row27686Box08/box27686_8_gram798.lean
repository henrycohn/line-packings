module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram790_right.bind (run row27686Orientation.signs 18 0x213032102173923021303210217321303210217321303210217387a175a1a47121303210))).map Grid.toRows)
private def box27686_8_gram798_run0 : Option (Grid 12) := box27686_8_gram798_run0Rows.map Grid.ofRows
private theorem box27686_8_gram798_run0_eq : (box27686_8_gram790_right.bind (run row27686Orientation.signs 18 0x213032102173923021303210217321303210217321303210217387a175a1a47121303210)) = box27686_8_gram798_run0 := by decide +kernel

private theorem box27686_8_gram798_run : box27686_8_gram790_right.bind (run row27686Orientation.signs 18 0x213032102173923021303210217321303210217321303210217387a175a1a47121303210) = box27686_8_gram798_run0 :=
  box27686_8_gram798_run0_eq

private def box27686_8_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram798_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram798_left : Option (Grid 12) := box27686_8_gram798_leftRows.map Grid.ofRows
private theorem box27686_8_gram798_left_eq : splitChild? row27686Orientation.signs box27686_8_gram798_run0 0 0 3 7 (48810529857805) false = box27686_8_gram798_left := by decide +kernel

private def box27686_8_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram798_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram798_right : Option (Grid 12) := box27686_8_gram798_rightRows.map Grid.ofRows
private theorem box27686_8_gram798_right_eq : splitChild? row27686Orientation.signs box27686_8_gram798_run0 0 0 3 7 (48810529857805) true = box27686_8_gram798_right := by decide +kernel

private def box27686_8_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram798_left.bind (run row27686Orientation.signs 28 0x61a5a6212130321061a5a6212130321061a5a2732173a65376536352213032105273217321303210217363722130321043a72173a3715371))).map Grid.toRows)
private def box27686_8_gram799_run0 : Option (Grid 12) := box27686_8_gram799_run0Rows.map Grid.ofRows
private theorem box27686_8_gram799_run0_eq : (box27686_8_gram798_left.bind (run row27686Orientation.signs 28 0x61a5a6212130321061a5a6212130321061a5a2732173a65376536352213032105273217321303210217363722130321043a72173a3715371)) = box27686_8_gram799_run0 := by decide +kernel

private theorem box27686_8_gram799_run : box27686_8_gram798_left.bind (run row27686Orientation.signs 28 0x61a5a6212130321061a5a6212130321061a5a2732173a65376536352213032105273217321303210217363722130321043a72173a3715371) = box27686_8_gram799_run0 :=
  box27686_8_gram799_run0_eq

private def box27686_8_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram799_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram799_left : Option (Grid 12) := box27686_8_gram799_leftRows.map Grid.ofRows
private theorem box27686_8_gram799_left_eq : splitChild? row27686Orientation.signs box27686_8_gram799_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram799_left := by decide +kernel

private def box27686_8_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram799_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram799_right : Option (Grid 12) := box27686_8_gram799_rightRows.map Grid.ofRows
private theorem box27686_8_gram799_right_eq : splitChild? row27686Orientation.signs box27686_8_gram799_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram799_right := by decide +kernel

private def box27686_8_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram799_left.bind (run row27686Orientation.signs 32 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a94032102173984032102173a0519741504197319031a62191403210217380739143904354717051504150314031321084a743a787a32173a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_8_gram800_run0 : Option (Grid 12) := box27686_8_gram800_run0Rows.map Grid.ofRows
private theorem box27686_8_gram800_run0_eq : (box27686_8_gram799_left.bind (run row27686Orientation.signs 32 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a94032102173984032102173a0519741504197319031a62191403210217380739143904354717051504150314031321084a743a787a32173a07275a1a4715471a371537143717031)) = box27686_8_gram800_run0 := by decide +kernel

private def box27686_8_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram800_run0.bind (run row27686Orientation.signs 21 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a940321021739840))).map Grid.toRows)
private def box27686_8_gram800_run32 : Option (Grid 12) := box27686_8_gram800_run32Rows.map Grid.ofRows
private theorem box27686_8_gram800_run32_eq : (box27686_8_gram800_run0.bind (run row27686Orientation.signs 21 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a940321021739840)) = box27686_8_gram800_run32 := by decide +kernel

private theorem box27686_8_gram800_run : box27686_8_gram799_left.bind (run row27686Orientation.signs 53 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a94032102173984032102173a0519741504197319031a62191403210217380739143904354717051504150314031321084a743a787a32173a07275a1a4715471a371537143717031) = box27686_8_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a94032102173984032102173a0519741504197319031a62191403210217380739143904354717051504150314031321084a743a787a32173a07275a1a4715471a371537143717031 box27686_8_gram800_run0_eq (box27686_8_gram800_run32_eq)

private def box27686_8_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram800_run32 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram800_left : Option (Grid 12) := box27686_8_gram800_leftRows.map Grid.ofRows
private theorem box27686_8_gram800_left_eq : splitChild? row27686Orientation.signs box27686_8_gram800_run32 0 0 1 10 (146842405722272) false = box27686_8_gram800_left := by decide +kernel

private def box27686_8_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram800_run32 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram800_right : Option (Grid 12) := box27686_8_gram800_rightRows.map Grid.ofRows
private theorem box27686_8_gram800_right_eq : splitChild? row27686Orientation.signs box27686_8_gram800_run32 0 0 1 10 (146842405722272) true = box27686_8_gram800_right := by decide +kernel

private def box27686_8_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram800_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719741973176219840914084a761a587a390a380a38493a9832173807387a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_8_gram801_run0 : Option (Grid 12) := box27686_8_gram801_run0Rows.map Grid.ofRows
private theorem box27686_8_gram801_run0_eq : (box27686_8_gram800_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719741973176219840914084a761a587a390a380a38493a9832173807387a1a471a371a051a341a6213210)) = box27686_8_gram801_run0 := by decide +kernel

private theorem box27686_8_gram801_run : box27686_8_gram800_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719741973176219840914084a761a587a390a380a38493a9832173807387a1a471a371a051a341a6213210) = box27686_8_gram801_run0 :=
  box27686_8_gram801_run0_eq

def box27686_8_gram801 : Tree 12 := .close 28 0x63b996b8b39898b69671867163719741973176219840914084a761a587a390a380a38493a9832173807387a1a471a371a051a341a6213210
private theorem box27686_8_gram801_checked : box27686_8_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram801_run (by decide +kernel)

private def box27686_8_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram800_right.bind (run row27686Orientation.signs 32 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273217395439143956296715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a651a051))).map Grid.toRows)
private def box27686_8_gram802_run0 : Option (Grid 12) := box27686_8_gram802_run0Rows.map Grid.ofRows
private theorem box27686_8_gram802_run0_eq : (box27686_8_gram800_right.bind (run row27686Orientation.signs 32 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273217395439143956296715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a651a051)) = box27686_8_gram802_run0 := by decide +kernel

private def box27686_8_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram802_run0.bind (run row27686Orientation.signs 32 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273))).map Grid.toRows)
private def box27686_8_gram802_run32 : Option (Grid 12) := box27686_8_gram802_run32Rows.map Grid.ofRows
private theorem box27686_8_gram802_run32_eq : (box27686_8_gram802_run0.bind (run row27686Orientation.signs 32 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273)) = box27686_8_gram802_run32 := by decide +kernel

private def box27686_8_gram802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram802_run32.bind (run row27686Orientation.signs 8 0x81b686a561a5b175b79475a3a693b193))).map Grid.toRows)
private def box27686_8_gram802_run64 : Option (Grid 12) := box27686_8_gram802_run64Rows.map Grid.ofRows
private theorem box27686_8_gram802_run64_eq : (box27686_8_gram802_run32.bind (run row27686Orientation.signs 8 0x81b686a561a5b175b79475a3a693b193)) = box27686_8_gram802_run64 := by decide +kernel

private theorem box27686_8_gram802_run : box27686_8_gram800_right.bind (run row27686Orientation.signs 72 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273217395439143956296715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a651a051) = box27686_8_gram802_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273217395439143956296715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a651a051 box27686_8_gram802_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273 box27686_8_gram802_run32_eq (box27686_8_gram802_run64_eq))

def box27686_8_gram802 : Tree 12 := .close 72 0x81b686a561a5b175b79475a3a693b193b57385738173a9539753b3a2b792a3829562b162873296716371826197419731762192a032a0a940914086b998b6b29661a5b79487a392a390a3a27382735273217395439143956296715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a651a051
private theorem box27686_8_gram802_checked : box27686_8_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram802_run (by decide +kernel)

def box27686_8_gram800 : Tree 12 := .split 53 0x98b62173967186217621321061a5a27382732173a621321061a521733210a2732173a94032102173984032102173a0519741504197319031a62191403210217380739143904354717051504150314031321084a743a787a32173a07275a1a4715471a371537143717031 1 10 (146842405722272) box27686_8_gram801 box27686_8_gram802
private theorem box27686_8_gram800_checked : box27686_8_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram800_run box27686_8_gram800_left_eq box27686_8_gram800_right_eq box27686_8_gram801_checked box27686_8_gram802_checked

private def box27686_8_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram799_right.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a0515041973186217621a9409140213032106175957475a3857382732173a07382a1547153714031762121303210a97487a375a321739143a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram803_run0 : Option (Grid 12) := box27686_8_gram803_run0Rows.map Grid.ofRows
private theorem box27686_8_gram803_run0_eq : (box27686_8_gram799_right.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a0515041973186217621a9409140213032106175957475a3857382732173a07382a1547153714031762121303210a97487a375a321739143a07287a1a471a371537143717031)) = box27686_8_gram803_run0 := by decide +kernel

private def box27686_8_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram803_run0.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a05150419731))).map Grid.toRows)
private def box27686_8_gram803_run32 : Option (Grid 12) := box27686_8_gram803_run32Rows.map Grid.ofRows
private theorem box27686_8_gram803_run32_eq : (box27686_8_gram803_run0.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a05150419731)) = box27686_8_gram803_run32 := by decide +kernel

private def box27686_8_gram803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram803_run32.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a2738273))).map Grid.toRows)
private def box27686_8_gram803_run64 : Option (Grid 12) := box27686_8_gram803_run64Rows.map Grid.ofRows
private theorem box27686_8_gram803_run64_eq : (box27686_8_gram803_run32.bind (run row27686Orientation.signs 32 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a2738273)) = box27686_8_gram803_run64 := by decide +kernel

private def box27686_8_gram803_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram803_run64.bind (run row27686Orientation.signs 6 0xa175716575a361737563a382))).map Grid.toRows)
private def box27686_8_gram803_run96 : Option (Grid 12) := box27686_8_gram803_run96Rows.map Grid.ofRows
private theorem box27686_8_gram803_run96_eq : (box27686_8_gram803_run64.bind (run row27686Orientation.signs 6 0xa175716575a361737563a382)) = box27686_8_gram803_run96 := by decide +kernel

private theorem box27686_8_gram803_run : box27686_8_gram799_right.bind (run row27686Orientation.signs 102 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a0515041973186217621a9409140213032106175957475a3857382732173a07382a1547153714031762121303210a97487a375a321739143a07287a1a471a371537143717031) = box27686_8_gram803_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a0515041973186217621a9409140213032106175957475a3857382732173a07382a1547153714031762121303210a97487a375a321739143a07287a1a471a371537143717031 box27686_8_gram803_run0_eq (run_from_eq row27686Orientation.signs 32 38 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a05150419731 box27686_8_gram803_run32_eq (run_from_eq row27686Orientation.signs 32 6 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a2738273 box27686_8_gram803_run64_eq (box27686_8_gram803_run96_eq)))

def box27686_8_gram803 : Tree 12 := .close 102 0xa175716575a361737563a3827632637153718261321086b963b9b39898b6617575a3a2738273a38276329671826197318621762191402130321086b963b9b39898b6617575a390a3a27382739853954396715471637153718261973186217621a94091402130321086b998b6617575a390a38573827321739853954396719571547153718261a0515041973186217621a9409140213032106175957475a3857382732173a07382a1547153714031762121303210a97487a375a321739143a07287a1a471a371537143717031
private theorem box27686_8_gram803_checked : box27686_8_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram803_run (by decide +kernel)

def box27686_8_gram799 : Tree 12 := .split 28 0x61a5a6212130321061a5a6212130321061a5a2732173a65376536352213032105273217321303210217363722130321043a72173a3715371 1 7 (-53069703326374) box27686_8_gram800 box27686_8_gram803
private theorem box27686_8_gram799_checked : box27686_8_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram799_run box27686_8_gram799_left_eq box27686_8_gram799_right_eq box27686_8_gram800_checked box27686_8_gram803_checked

private def box27686_8_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram798_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_8_gram804_run0 : Option (Grid 12) := box27686_8_gram804_run0Rows.map Grid.ofRows
private theorem box27686_8_gram804_run0_eq : (box27686_8_gram798_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_8_gram804_run0 := by decide +kernel

private theorem box27686_8_gram804_run : box27686_8_gram798_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_8_gram804_run0 :=
  box27686_8_gram804_run0_eq

private def box27686_8_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram804_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram804_left : Option (Grid 12) := box27686_8_gram804_leftRows.map Grid.ofRows
private theorem box27686_8_gram804_left_eq : splitChild? row27686Orientation.signs box27686_8_gram804_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram804_left := by decide +kernel

private def box27686_8_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram804_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram804_right : Option (Grid 12) := box27686_8_gram804_rightRows.map Grid.ofRows
private theorem box27686_8_gram804_right_eq : splitChild? row27686Orientation.signs box27686_8_gram804_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram804_right := by decide +kernel

private def box27686_8_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram804_left.bind (run row27686Orientation.signs 32 0x762161a5a27382732173a62132a061a5a62161a58493a65376536352a0519741973150319840a27352732173807391436372537150414031327084a743a787a3a07275a1a4715471a37143717031))).map Grid.toRows)
private def box27686_8_gram805_run0 : Option (Grid 12) := box27686_8_gram805_run0Rows.map Grid.ofRows
private theorem box27686_8_gram805_run0_eq : (box27686_8_gram804_left.bind (run row27686Orientation.signs 32 0x762161a5a27382732173a62132a061a5a62161a58493a65376536352a0519741973150319840a27352732173807391436372537150414031327084a743a787a3a07275a1a4715471a37143717031)) = box27686_8_gram805_run0 := by decide +kernel

private def box27686_8_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram805_run0.bind (run row27686Orientation.signs 7 0x762161a5a27382732173a62132a0))).map Grid.toRows)
private def box27686_8_gram805_run32 : Option (Grid 12) := box27686_8_gram805_run32Rows.map Grid.ofRows
private theorem box27686_8_gram805_run32_eq : (box27686_8_gram805_run0.bind (run row27686Orientation.signs 7 0x762161a5a27382732173a62132a0)) = box27686_8_gram805_run32 := by decide +kernel

private theorem box27686_8_gram805_run : box27686_8_gram804_left.bind (run row27686Orientation.signs 39 0x762161a5a27382732173a62132a061a5a62161a58493a65376536352a0519741973150319840a27352732173807391436372537150414031327084a743a787a3a07275a1a4715471a37143717031) = box27686_8_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x762161a5a27382732173a62132a061a5a62161a58493a65376536352a0519741973150319840a27352732173807391436372537150414031327084a743a787a3a07275a1a4715471a37143717031 box27686_8_gram805_run0_eq (box27686_8_gram805_run32_eq)

private def box27686_8_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram805_run32 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram805_left : Option (Grid 12) := box27686_8_gram805_leftRows.map Grid.ofRows
private theorem box27686_8_gram805_left_eq : splitChild? row27686Orientation.signs box27686_8_gram805_run32 0 0 1 10 (146842405722272) false = box27686_8_gram805_left := by decide +kernel

private def box27686_8_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram805_run32 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram805_right : Option (Grid 12) := box27686_8_gram805_rightRows.map Grid.ofRows
private theorem box27686_8_gram805_right_eq : splitChild? row27686Orientation.signs box27686_8_gram805_run32 0 0 1 10 (146842405722272) true = box27686_8_gram805_right := by decide +kernel

private def box27686_8_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram805_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a761a587a380a387a1a471a371a621))).map Grid.toRows)
private def box27686_8_gram806_run0 : Option (Grid 12) := box27686_8_gram806_run0Rows.map Grid.ofRows
private theorem box27686_8_gram806_run0_eq : (box27686_8_gram805_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a761a587a380a387a1a471a371a621)) = box27686_8_gram806_run0 := by decide +kernel

private theorem box27686_8_gram806_run : box27686_8_gram805_left.bind (run row27686Orientation.signs 14 0x86b996b898b696718671984084a761a587a380a387a1a471a371a621) = box27686_8_gram806_run0 :=
  box27686_8_gram806_run0_eq

def box27686_8_gram806 : Tree 12 := .close 14 0x86b996b898b696718671984084a761a587a380a387a1a471a371a621
private theorem box27686_8_gram806_checked : box27686_8_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram805_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram806_run (by decide +kernel)

private def box27686_8_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram805_right.bind (run row27686Orientation.signs 32 0x96b898b6967197419731862176219840914086b921a798b661a590a3a27382732173807396718261a6519741a621862132a0a9409840914084a7617587a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_8_gram807_run0 : Option (Grid 12) := box27686_8_gram807_run0Rows.map Grid.ofRows
private theorem box27686_8_gram807_run0_eq : (box27686_8_gram805_right.bind (run row27686Orientation.signs 32 0x96b898b6967197419731862176219840914086b921a798b661a590a3a27382732173807396718261a6519741a621862132a0a9409840914084a7617587a3a27387a175a182a1a471a371)) = box27686_8_gram807_run0 := by decide +kernel

private def box27686_8_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram807_run0.bind (run row27686Orientation.signs 5 0x96b898b6967197419731))).map Grid.toRows)
private def box27686_8_gram807_run32 : Option (Grid 12) := box27686_8_gram807_run32Rows.map Grid.ofRows
private theorem box27686_8_gram807_run32_eq : (box27686_8_gram807_run0.bind (run row27686Orientation.signs 5 0x96b898b6967197419731)) = box27686_8_gram807_run32 := by decide +kernel

private theorem box27686_8_gram807_run : box27686_8_gram805_right.bind (run row27686Orientation.signs 37 0x96b898b6967197419731862176219840914086b921a798b661a590a3a27382732173807396718261a6519741a621862132a0a9409840914084a7617587a3a27387a175a182a1a471a371) = box27686_8_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b6967197419731862176219840914086b921a798b661a590a3a27382732173807396718261a6519741a621862132a0a9409840914084a7617587a3a27387a175a182a1a471a371 box27686_8_gram807_run0_eq (box27686_8_gram807_run32_eq)

def box27686_8_gram807 : Tree 12 := .close 37 0x96b898b6967197419731862176219840914086b921a798b661a590a3a27382732173807396718261a6519741a621862132a0a9409840914084a7617587a3a27387a175a182a1a471a371
private theorem box27686_8_gram807_checked : box27686_8_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram805_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram807_run (by decide +kernel)

def box27686_8_gram805 : Tree 12 := .split 39 0x762161a5a27382732173a62132a061a5a62161a58493a65376536352a0519741973150319840a27352732173807391436372537150414031327084a743a787a3a07275a1a4715471a37143717031 1 10 (146842405722272) box27686_8_gram806 box27686_8_gram807
private theorem box27686_8_gram805_checked : box27686_8_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram805_run box27686_8_gram805_left_eq box27686_8_gram805_right_eq box27686_8_gram806_checked box27686_8_gram807_checked

private def box27686_8_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram804_right.bind (run row27686Orientation.signs 32 0x76218273617587a32173a372762132a061a5a2732173a07380737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607287a175a1a3715371437170313210))).map Grid.toRows)
private def box27686_8_gram808_run0 : Option (Grid 12) := box27686_8_gram808_run0Rows.map Grid.ofRows
private theorem box27686_8_gram808_run0_eq : (box27686_8_gram804_right.bind (run row27686Orientation.signs 32 0x76218273617587a32173a372762132a061a5a2732173a07380737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607287a175a1a3715371437170313210)) = box27686_8_gram808_run0 := by decide +kernel

private def box27686_8_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram808_run0.bind (run row27686Orientation.signs 14 0x76218273617587a32173a372762132a061a5a2732173a07380737051))).map Grid.toRows)
private def box27686_8_gram808_run32 : Option (Grid 12) := box27686_8_gram808_run32Rows.map Grid.ofRows
private theorem box27686_8_gram808_run32_eq : (box27686_8_gram808_run0.bind (run row27686Orientation.signs 14 0x76218273617587a32173a372762132a061a5a2732173a07380737051)) = box27686_8_gram808_run32 := by decide +kernel

private theorem box27686_8_gram808_run : box27686_8_gram804_right.bind (run row27686Orientation.signs 46 0x76218273617587a32173a372762132a061a5a2732173a07380737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607287a175a1a3715371437170313210) = box27686_8_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x76218273617587a32173a372762132a061a5a2732173a07380737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607287a175a1a3715371437170313210 box27686_8_gram808_run0_eq (box27686_8_gram808_run32_eq)

private def box27686_8_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram808_run32 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram808_left : Option (Grid 12) := box27686_8_gram808_leftRows.map Grid.ofRows
private theorem box27686_8_gram808_left_eq : splitChild? row27686Orientation.signs box27686_8_gram808_run32 0 0 1 10 (146842405722272) false = box27686_8_gram808_left := by decide +kernel

private def box27686_8_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram808_run32 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram808_right : Option (Grid 12) := box27686_8_gram808_rightRows.map Grid.ofRows
private theorem box27686_8_gram808_right_eq : splitChild? row27686Orientation.signs box27686_8_gram808_run32 0 0 1 10 (146842405722272) true = box27686_8_gram808_right := by decide +kernel

private def box27686_8_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram808_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b663758671984084a7617587a380a375a19671a471a371))).map Grid.toRows)
private def box27686_8_gram809_run0 : Option (Grid 12) := box27686_8_gram809_run0Rows.map Grid.ofRows
private theorem box27686_8_gram809_run0_eq : (box27686_8_gram808_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b663758671984084a7617587a380a375a19671a471a371)) = box27686_8_gram809_run0 := by decide +kernel

private theorem box27686_8_gram809_run : box27686_8_gram808_left.bind (run row27686Orientation.signs 15 0x63b996b8b39898b663758671984084a7617587a380a375a19671a471a371) = box27686_8_gram809_run0 :=
  box27686_8_gram809_run0_eq

def box27686_8_gram809 : Tree 12 := .close 15 0x63b996b8b39898b663758671984084a7617587a380a375a19671a471a371
private theorem box27686_8_gram809_checked : box27686_8_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram808_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram809_run (by decide +kernel)

private def box27686_8_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram808_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826182a032a086b921a798b661a587a380a3a2732173a073a372a6719671705197318621762132a09840914084a721a7617587a3a273a07387a175a180a1a471a37182618621))).map Grid.toRows)
private def box27686_8_gram810_run0 : Option (Grid 12) := box27686_8_gram810_run0Rows.map Grid.ofRows
private theorem box27686_8_gram810_run0_eq : (box27686_8_gram808_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826182a032a086b921a798b661a587a380a3a2732173a073a372a6719671705197318621762132a09840914084a721a7617587a3a273a07387a175a180a1a471a37182618621)) = box27686_8_gram810_run0 := by decide +kernel

private def box27686_8_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram810_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382a372826182a032a0))).map Grid.toRows)
private def box27686_8_gram810_run32 : Option (Grid 12) := box27686_8_gram810_run32Rows.map Grid.ofRows
private theorem box27686_8_gram810_run32_eq : (box27686_8_gram810_run0.bind (run row27686Orientation.signs 8 0xa283a2738273a382a372826182a032a0)) = box27686_8_gram810_run32 := by decide +kernel

private theorem box27686_8_gram810_run : box27686_8_gram808_right.bind (run row27686Orientation.signs 40 0xa283a2738273a382a372826182a032a086b921a798b661a587a380a3a2732173a073a372a6719671705197318621762132a09840914084a721a7617587a3a273a07387a175a180a1a471a37182618621) = box27686_8_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa283a2738273a382a372826182a032a086b921a798b661a587a380a3a2732173a073a372a6719671705197318621762132a09840914084a721a7617587a3a273a07387a175a180a1a471a37182618621 box27686_8_gram810_run0_eq (box27686_8_gram810_run32_eq)

def box27686_8_gram810 : Tree 12 := .close 40 0xa283a2738273a382a372826182a032a086b921a798b661a587a380a3a2732173a073a372a6719671705197318621762132a09840914084a721a7617587a3a273a07387a175a180a1a471a37182618621
private theorem box27686_8_gram810_checked : box27686_8_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram810_run (by decide +kernel)

def box27686_8_gram808 : Tree 12 := .split 46 0x76218273617587a32173a372762132a061a5a2732173a07380737051504197315031a62132a061a5a2732173a6537653635254715371403132a06320321087a3a27352732173a0739143a072607287a175a1a3715371437170313210 1 10 (146842405722272) box27686_8_gram809 box27686_8_gram810
private theorem box27686_8_gram808_checked : box27686_8_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram804_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram808_run box27686_8_gram808_left_eq box27686_8_gram808_right_eq box27686_8_gram809_checked box27686_8_gram810_checked

def box27686_8_gram804 : Tree 12 := .split 2 0x43a7a371 1 7 (-53069703326374) box27686_8_gram805 box27686_8_gram808
private theorem box27686_8_gram804_checked : box27686_8_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram804_run box27686_8_gram804_left_eq box27686_8_gram804_right_eq box27686_8_gram805_checked box27686_8_gram808_checked

def box27686_8_gram798 : Tree 12 := .split 18 0x213032102173923021303210217321303210217321303210217387a175a1a47121303210 3 7 (48810529857805) box27686_8_gram799 box27686_8_gram804
theorem box27686_8_gram798_checked : box27686_8_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram798_run box27686_8_gram798_left_eq box27686_8_gram798_right_eq box27686_8_gram799_checked box27686_8_gram804_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
