module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2705_run : box27686_27_gram2687_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2687_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2687_right

private def box27686_27_gram2705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_right 0 0 1 7 (-40292642238764) false).map Grid.toRows)
private def box27686_27_gram2705_left : Option (Grid 12) := box27686_27_gram2705_leftRows.map Grid.ofRows
private theorem box27686_27_gram2705_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_right 0 0 1 7 (-40292642238764) false = box27686_27_gram2705_left := by decide +kernel

private def box27686_27_gram2705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2687_right 0 0 1 7 (-40292642238764) true).map Grid.toRows)
private def box27686_27_gram2705_right : Option (Grid 12) := box27686_27_gram2705_rightRows.map Grid.ofRows
private theorem box27686_27_gram2705_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2687_right 0 0 1 7 (-40292642238764) true = box27686_27_gram2705_right := by decide +kernel

private def box27686_27_gram2706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2705_left.bind (run row27686Orientation.signs 15 0xa27121303210213032102130321021303210a0512130504375a143713271))).map Grid.toRows)
private def box27686_27_gram2706_run0 : Option (Grid 12) := box27686_27_gram2706_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2706_run0_eq : (box27686_27_gram2705_left.bind (run row27686Orientation.signs 15 0xa27121303210213032102130321021303210a0512130504375a143713271)) = box27686_27_gram2706_run0 := by decide +kernel

private theorem box27686_27_gram2706_run : box27686_27_gram2705_left.bind (run row27686Orientation.signs 15 0xa27121303210213032102130321021303210a0512130504375a143713271) = box27686_27_gram2706_run0 :=
  box27686_27_gram2706_run0_eq

private def box27686_27_gram2706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2706_run0 0 0 3 7 (126522231169812) false).map Grid.toRows)
private def box27686_27_gram2706_left : Option (Grid 12) := box27686_27_gram2706_leftRows.map Grid.ofRows
private theorem box27686_27_gram2706_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2706_run0 0 0 3 7 (126522231169812) false = box27686_27_gram2706_left := by decide +kernel

private def box27686_27_gram2706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2706_run0 0 0 3 7 (126522231169812) true).map Grid.toRows)
private def box27686_27_gram2706_right : Option (Grid 12) := box27686_27_gram2706_rightRows.map Grid.ofRows
private theorem box27686_27_gram2706_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2706_run0 0 0 3 7 (126522231169812) true = box27686_27_gram2706_right := by decide +kernel

private def box27686_27_gram2707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2706_left.bind (run row27686Orientation.signs 4 0x503187a3a3715371))).map Grid.toRows)
private def box27686_27_gram2707_run0 : Option (Grid 12) := box27686_27_gram2707_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2707_run0_eq : (box27686_27_gram2706_left.bind (run row27686Orientation.signs 4 0x503187a3a3715371)) = box27686_27_gram2707_run0 := by decide +kernel

private theorem box27686_27_gram2707_run : box27686_27_gram2706_left.bind (run row27686Orientation.signs 4 0x503187a3a3715371) = box27686_27_gram2707_run0 :=
  box27686_27_gram2707_run0_eq

private def box27686_27_gram2707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2707_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram2707_left : Option (Grid 12) := box27686_27_gram2707_leftRows.map Grid.ofRows
private theorem box27686_27_gram2707_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2707_run0 0 0 1 10 (107299416468302) false = box27686_27_gram2707_left := by decide +kernel

private def box27686_27_gram2707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2707_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram2707_right : Option (Grid 12) := box27686_27_gram2707_rightRows.map Grid.ofRows
private theorem box27686_27_gram2707_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2707_run0 0 0 1 10 (107299416468302) true = box27686_27_gram2707_right := by decide +kernel

private def box27686_27_gram2708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2707_left.bind (run row27686Orientation.signs 8 0x405184a787a175a154a152a1a471a051))).map Grid.toRows)
private def box27686_27_gram2708_run0 : Option (Grid 12) := box27686_27_gram2708_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2708_run0_eq : (box27686_27_gram2707_left.bind (run row27686Orientation.signs 8 0x405184a787a175a154a152a1a471a051)) = box27686_27_gram2708_run0 := by decide +kernel

private theorem box27686_27_gram2708_run : box27686_27_gram2707_left.bind (run row27686Orientation.signs 8 0x405184a787a175a154a152a1a471a051) = box27686_27_gram2708_run0 :=
  box27686_27_gram2708_run0_eq

private def box27686_27_gram2708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2708_run0 0 0 1 7 (-46323920989044) false).map Grid.toRows)
private def box27686_27_gram2708_left : Option (Grid 12) := box27686_27_gram2708_leftRows.map Grid.ofRows
private theorem box27686_27_gram2708_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2708_run0 0 0 1 7 (-46323920989044) false = box27686_27_gram2708_left := by decide +kernel

private def box27686_27_gram2708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2708_run0 0 0 1 7 (-46323920989044) true).map Grid.toRows)
private def box27686_27_gram2708_right : Option (Grid 12) := box27686_27_gram2708_rightRows.map Grid.ofRows
private theorem box27686_27_gram2708_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2708_run0 0 0 1 7 (-46323920989044) true = box27686_27_gram2708_right := by decide +kernel

private def box27686_27_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2708_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a18571954185419731762184909840213032108173807376539143615287a152a1408154715371527184a0213063208173807387a175a1a47184713271a07187317031))).map Grid.toRows)
private def box27686_27_gram2709_run0 : Option (Grid 12) := box27686_27_gram2709_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2709_run0_eq : (box27686_27_gram2708_left.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a18571954185419731762184909840213032108173807376539143615287a152a1408154715371527184a0213063208173807387a175a1a47184713271a07187317031)) = box27686_27_gram2709_run0 := by decide +kernel

private def box27686_27_gram2709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2709_run0.bind (run row27686Orientation.signs 7 0x86b996b896758675978387a18571))).map Grid.toRows)
private def box27686_27_gram2709_run32 : Option (Grid 12) := box27686_27_gram2709_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2709_run32_eq : (box27686_27_gram2709_run0.bind (run row27686Orientation.signs 7 0x86b996b896758675978387a18571)) = box27686_27_gram2709_run32 := by decide +kernel

private theorem box27686_27_gram2709_run : box27686_27_gram2708_left.bind (run row27686Orientation.signs 39 0x86b996b896758675978387a18571954185419731762184909840213032108173807376539143615287a152a1408154715371527184a0213063208173807387a175a1a47184713271a07187317031) = box27686_27_gram2709_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b896758675978387a18571954185419731762184909840213032108173807376539143615287a152a1408154715371527184a0213063208173807387a175a1a47184713271a07187317031 box27686_27_gram2709_run0_eq (box27686_27_gram2709_run32_eq)

def box27686_27_gram2709 : Tree 12 := .close 39 0x86b996b896758675978387a18571954185419731762184909840213032108173807376539143615287a152a1408154715371527184a0213063208173807387a175a1a47184713271a07187317031
private theorem box27686_27_gram2709_checked : box27686_27_gram2709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2708_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2709_run (by decide +kernel)

private def box27686_27_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2708_right.bind (run row27686Orientation.signs 32 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840213061a5817380739143904376a287a18571547170514031a62184a082a084903270984043a78173a07380739043615275a1a471a3714371a271527187317031))).map Grid.toRows)
private def box27686_27_gram2710_run0 : Option (Grid 12) := box27686_27_gram2710_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2710_run0_eq : (box27686_27_gram2708_right.bind (run row27686Orientation.signs 32 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840213061a5817380739143904376a287a18571547170514031a62184a082a084903270984043a78173a07380739043615275a1a471a3714371a271527187317031)) = box27686_27_gram2710_run0 := by decide +kernel

private def box27686_27_gram2710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2710_run0.bind (run row27686Orientation.signs 21 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840))).map Grid.toRows)
private def box27686_27_gram2710_run32 : Option (Grid 12) := box27686_27_gram2710_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2710_run32_eq : (box27686_27_gram2710_run0.bind (run row27686Orientation.signs 21 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840)) = box27686_27_gram2710_run32 := by decide +kernel

private theorem box27686_27_gram2710_run : box27686_27_gram2708_right.bind (run row27686Orientation.signs 53 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840213061a5817380739143904376a287a18571547170514031a62184a082a084903270984043a78173a07380739043615275a1a471a3714371a271527187317031) = box27686_27_gram2710_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840213061a5817380739143904376a287a18571547170514031a62184a082a084903270984043a78173a07380739043615275a1a471a3714371a271527187317031 box27686_27_gram2710_run0_eq (box27686_27_gram2710_run32_eq)

def box27686_27_gram2710 : Tree 12 := .close 53 0x608260727681608182718261213086b996b8967586756175974195418541973186217621849032709840213061a5817380739143904376a287a18571547170514031a62184a082a084903270984043a78173a07380739043615275a1a471a3714371a271527187317031
private theorem box27686_27_gram2710_checked : box27686_27_gram2710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2708_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2710_run (by decide +kernel)

def box27686_27_gram2708 : Tree 12 := .split 8 0x405184a787a175a154a152a1a471a051 1 7 (-46323920989044) box27686_27_gram2709 box27686_27_gram2710
private theorem box27686_27_gram2708_checked : box27686_27_gram2708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2707_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2708_run box27686_27_gram2708_left_eq box27686_27_gram2708_right_eq box27686_27_gram2709_checked box27686_27_gram2710_checked

private def box27686_27_gram2711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2707_right.bind (run row27686Orientation.signs 8 0x87a1405187a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2711_run0 : Option (Grid 12) := box27686_27_gram2711_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2711_run0_eq : (box27686_27_gram2707_right.bind (run row27686Orientation.signs 8 0x87a1405187a375a154a1a471a371a051)) = box27686_27_gram2711_run0 := by decide +kernel

private theorem box27686_27_gram2711_run : box27686_27_gram2707_right.bind (run row27686Orientation.signs 8 0x87a1405187a375a154a1a471a371a051) = box27686_27_gram2711_run0 :=
  box27686_27_gram2711_run0_eq

private def box27686_27_gram2711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2711_run0 0 0 1 7 (-46323920989044) false).map Grid.toRows)
private def box27686_27_gram2711_left : Option (Grid 12) := box27686_27_gram2711_leftRows.map Grid.ofRows
private theorem box27686_27_gram2711_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2711_run0 0 0 1 7 (-46323920989044) false = box27686_27_gram2711_left := by decide +kernel

private def box27686_27_gram2711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2711_run0 0 0 1 7 (-46323920989044) true).map Grid.toRows)
private def box27686_27_gram2711_right : Option (Grid 12) := box27686_27_gram2711_rightRows.map Grid.ofRows
private theorem box27686_27_gram2711_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2711_run0 0 0 1 7 (-46323920989044) true = box27686_27_gram2711_right := by decide +kernel

private def box27686_27_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2711_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975398439571435195418621762184a082a09740213061a58193765398439143804354715371a2714351705154314031a62198a084a03270a9402130632043a7a0738073615287a175a1a4715471a371a27152713271705175317031))).map Grid.toRows)
private def box27686_27_gram2712_run0 : Option (Grid 12) := box27686_27_gram2712_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2712_run0_eq : (box27686_27_gram2711_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975398439571435195418621762184a082a09740213061a58193765398439143804354715371a2714351705154314031a62198a084a03270a9402130632043a7a0738073615287a175a1a4715471a371a27152713271705175317031)) = box27686_27_gram2712_run0 := by decide +kernel

private def box27686_27_gram2712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2712_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975398439571435195418621762184a082a09740213061a581937653))).map Grid.toRows)
private def box27686_27_gram2712_run32 : Option (Grid 12) := box27686_27_gram2712_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2712_run32_eq : (box27686_27_gram2712_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975398439571435195418621762184a082a09740213061a581937653)) = box27686_27_gram2712_run32 := by decide +kernel

private theorem box27686_27_gram2712_run : box27686_27_gram2711_left.bind (run row27686Orientation.signs 50 0x86b996b898b69675975398439571435195418621762184a082a09740213061a58193765398439143804354715371a2714351705154314031a62198a084a03270a9402130632043a7a0738073615287a175a1a4715471a371a27152713271705175317031) = box27686_27_gram2712_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b69675975398439571435195418621762184a082a09740213061a58193765398439143804354715371a2714351705154314031a62198a084a03270a9402130632043a7a0738073615287a175a1a4715471a371a27152713271705175317031 box27686_27_gram2712_run0_eq (box27686_27_gram2712_run32_eq)

def box27686_27_gram2712 : Tree 12 := .close 50 0x86b996b898b69675975398439571435195418621762184a082a09740213061a58193765398439143804354715371a2714351705154314031a62198a084a03270a9402130632043a7a0738073615287a175a1a4715471a371a27152713271705175317031
private theorem box27686_27_gram2712_checked : box27686_27_gram2712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2711_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2712_run (by decide +kernel)

private def box27686_27_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2711_right.bind (run row27686Orientation.signs 32 0x98b69675867176219840213086b9967561759541762184a032709840615252a1957154715271403184a08490213032a78493a07380739143904376a275a1a3714371a27197317031))).map Grid.toRows)
private def box27686_27_gram2713_run0 : Option (Grid 12) := box27686_27_gram2713_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2713_run0_eq : (box27686_27_gram2711_right.bind (run row27686Orientation.signs 32 0x98b69675867176219840213086b9967561759541762184a032709840615252a1957154715271403184a08490213032a78493a07380739143904376a275a1a3714371a27197317031)) = box27686_27_gram2713_run0 := by decide +kernel

private def box27686_27_gram2713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2713_run0.bind (run row27686Orientation.signs 4 0x98b6967586717621))).map Grid.toRows)
private def box27686_27_gram2713_run32 : Option (Grid 12) := box27686_27_gram2713_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2713_run32_eq : (box27686_27_gram2713_run0.bind (run row27686Orientation.signs 4 0x98b6967586717621)) = box27686_27_gram2713_run32 := by decide +kernel

private theorem box27686_27_gram2713_run : box27686_27_gram2711_right.bind (run row27686Orientation.signs 36 0x98b69675867176219840213086b9967561759541762184a032709840615252a1957154715271403184a08490213032a78493a07380739143904376a275a1a3714371a27197317031) = box27686_27_gram2713_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675867176219840213086b9967561759541762184a032709840615252a1957154715271403184a08490213032a78493a07380739143904376a275a1a3714371a27197317031 box27686_27_gram2713_run0_eq (box27686_27_gram2713_run32_eq)

def box27686_27_gram2713 : Tree 12 := .close 36 0x98b69675867176219840213086b9967561759541762184a032709840615252a1957154715271403184a08490213032a78493a07380739143904376a275a1a3714371a27197317031
private theorem box27686_27_gram2713_checked : box27686_27_gram2713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2711_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2713_run (by decide +kernel)

def box27686_27_gram2711 : Tree 12 := .split 8 0x87a1405187a375a154a1a471a371a051 1 7 (-46323920989044) box27686_27_gram2712 box27686_27_gram2713
private theorem box27686_27_gram2711_checked : box27686_27_gram2711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2707_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2711_run box27686_27_gram2711_left_eq box27686_27_gram2711_right_eq box27686_27_gram2712_checked box27686_27_gram2713_checked

def box27686_27_gram2707 : Tree 12 := .split 4 0x503187a3a3715371 1 10 (107299416468302) box27686_27_gram2708 box27686_27_gram2711
private theorem box27686_27_gram2707_checked : box27686_27_gram2707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2706_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2707_run box27686_27_gram2707_left_eq box27686_27_gram2707_right_eq box27686_27_gram2708_checked box27686_27_gram2711_checked

private def box27686_27_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2706_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957197318621762182a09830213032106175a073807391439043a37287a1762187a2615282a1a271527182a0213082a7a0738073437132717651873175317031))).map Grid.toRows)
private def box27686_27_gram2714_run0 : Option (Grid 12) := box27686_27_gram2714_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2714_run0_eq : (box27686_27_gram2706_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675957197318621762182a09830213032106175a073807391439043a37287a1762187a2615282a1a271527182a0213082a7a0738073437132717651873175317031)) = box27686_27_gram2714_run0 := by decide +kernel

private def box27686_27_gram2714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2714_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_27_gram2714_run32 : Option (Grid 12) := box27686_27_gram2714_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2714_run32_eq : (box27686_27_gram2714_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_27_gram2714_run32 := by decide +kernel

private theorem box27686_27_gram2714_run : box27686_27_gram2706_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675957197318621762182a09830213032106175a073807391439043a37287a1762187a2615282a1a271527182a0213082a7a0738073437132717651873175317031) = box27686_27_gram2714_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675957197318621762182a09830213032106175a073807391439043a37287a1762187a2615282a1a271527182a0213082a7a0738073437132717651873175317031 box27686_27_gram2714_run0_eq (box27686_27_gram2714_run32_eq)

def box27686_27_gram2714 : Tree 12 := .close 36 0x86b996b898b69675957197318621762182a09830213032106175a073807391439043a37287a1762187a2615282a1a271527182a0213082a7a0738073437132717651873175317031
private theorem box27686_27_gram2714_checked : box27686_27_gram2714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2706_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2714_run (by decide +kernel)

def box27686_27_gram2706 : Tree 12 := .split 15 0xa27121303210213032102130321021303210a0512130504375a143713271 3 7 (126522231169812) box27686_27_gram2707 box27686_27_gram2714
private theorem box27686_27_gram2706_checked : box27686_27_gram2706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2705_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2706_run box27686_27_gram2706_left_eq box27686_27_gram2706_right_eq box27686_27_gram2707_checked box27686_27_gram2714_checked

private def box27686_27_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2705_right.bind (run row27686Orientation.signs 10 0xa051974197314031439040939143904350434371))).map Grid.toRows)
private def box27686_27_gram2715_run0 : Option (Grid 12) := box27686_27_gram2715_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2715_run0_eq : (box27686_27_gram2705_right.bind (run row27686Orientation.signs 10 0xa051974197314031439040939143904350434371)) = box27686_27_gram2715_run0 := by decide +kernel

private theorem box27686_27_gram2715_run : box27686_27_gram2705_right.bind (run row27686Orientation.signs 10 0xa051974197314031439040939143904350434371) = box27686_27_gram2715_run0 :=
  box27686_27_gram2715_run0_eq

private def box27686_27_gram2715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2715_run0 0 0 3 7 (126522231169812) false).map Grid.toRows)
private def box27686_27_gram2715_left : Option (Grid 12) := box27686_27_gram2715_leftRows.map Grid.ofRows
private theorem box27686_27_gram2715_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2715_run0 0 0 3 7 (126522231169812) false = box27686_27_gram2715_left := by decide +kernel

private def box27686_27_gram2715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2715_run0 0 0 3 7 (126522231169812) true).map Grid.toRows)
private def box27686_27_gram2715_right : Option (Grid 12) := box27686_27_gram2715_rightRows.map Grid.ofRows
private theorem box27686_27_gram2715_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2715_run0 0 0 3 7 (126522231169812) true = box27686_27_gram2715_right := by decide +kernel

private def box27686_27_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2715_left.bind (run row27686Orientation.signs 7 0x2130327032a787a3a072a3717031))).map Grid.toRows)
private def box27686_27_gram2716_run0 : Option (Grid 12) := box27686_27_gram2716_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2716_run0_eq : (box27686_27_gram2715_left.bind (run row27686Orientation.signs 7 0x2130327032a787a3a072a3717031)) = box27686_27_gram2716_run0 := by decide +kernel

private theorem box27686_27_gram2716_run : box27686_27_gram2715_left.bind (run row27686Orientation.signs 7 0x2130327032a787a3a072a3717031) = box27686_27_gram2716_run0 :=
  box27686_27_gram2716_run0_eq

private def box27686_27_gram2716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2716_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram2716_left : Option (Grid 12) := box27686_27_gram2716_leftRows.map Grid.ofRows
private theorem box27686_27_gram2716_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2716_run0 0 0 1 10 (107299416468302) false = box27686_27_gram2716_left := by decide +kernel

private def box27686_27_gram2716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2716_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram2716_right : Option (Grid 12) := box27686_27_gram2716_rightRows.map Grid.ofRows
private theorem box27686_27_gram2716_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2716_run0 0 0 1 10 (107299416468302) true = box27686_27_gram2716_right := by decide +kernel

private def box27686_27_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2716_left.bind (run row27686Orientation.signs 2 0x4390a941))).map Grid.toRows)
private def box27686_27_gram2717_run0 : Option (Grid 12) := box27686_27_gram2717_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2717_run0_eq : (box27686_27_gram2716_left.bind (run row27686Orientation.signs 2 0x4390a941)) = box27686_27_gram2717_run0 := by decide +kernel

private theorem box27686_27_gram2717_run : box27686_27_gram2716_left.bind (run row27686Orientation.signs 2 0x4390a941) = box27686_27_gram2717_run0 :=
  box27686_27_gram2717_run0_eq

private def box27686_27_gram2717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2717_run0 0 0 1 7 (-34261363488484) false).map Grid.toRows)
private def box27686_27_gram2717_left : Option (Grid 12) := box27686_27_gram2717_leftRows.map Grid.ofRows
private theorem box27686_27_gram2717_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2717_run0 0 0 1 7 (-34261363488484) false = box27686_27_gram2717_left := by decide +kernel

private def box27686_27_gram2717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2717_run0 0 0 1 7 (-34261363488484) true).map Grid.toRows)
private def box27686_27_gram2717_right : Option (Grid 12) := box27686_27_gram2717_rightRows.map Grid.ofRows
private theorem box27686_27_gram2717_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2717_run0 0 0 1 7 (-34261363488484) true = box27686_27_gram2717_right := by decide +kernel

private def box27686_27_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2717_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a07692615252a1527140519541503192a0a9402130a97154715371a2713270213032a7a073807390436372a07287a175a1a471a3714371974197317031))).map Grid.toRows)
private def box27686_27_gram2718_run0 : Option (Grid 12) := box27686_27_gram2718_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2718_run0_eq : (box27686_27_gram2717_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198406175762184a07692615252a1527140519541503192a0a9402130a97154715371a2713270213032a7a073807390436372a07287a175a1a471a3714371974197317031)) = box27686_27_gram2718_run0 := by decide +kernel

private def box27686_27_gram2718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2718_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967563758671762198406175))).map Grid.toRows)
private def box27686_27_gram2718_run32 : Option (Grid 12) := box27686_27_gram2718_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2718_run32_eq : (box27686_27_gram2718_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967563758671762198406175)) = box27686_27_gram2718_run32 := by decide +kernel

private theorem box27686_27_gram2718_run : box27686_27_gram2717_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b6967563758671762198406175762184a07692615252a1527140519541503192a0a9402130a97154715371a2713270213032a7a073807390436372a07287a175a1a471a3714371974197317031) = box27686_27_gram2718_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6967563758671762198406175762184a07692615252a1527140519541503192a0a9402130a97154715371a2713270213032a7a073807390436372a07287a175a1a471a3714371974197317031 box27686_27_gram2718_run0_eq (box27686_27_gram2718_run32_eq)

def box27686_27_gram2718 : Tree 12 := .close 42 0x63b996b8b39898b6967563758671762198406175762184a07692615252a1527140519541503192a0a9402130a97154715371a2713270213032a7a073807390436372a07287a175a1a471a3714371974197317031
private theorem box27686_27_gram2718_checked : box27686_27_gram2718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2717_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2718_run (by decide +kernel)

private def box27686_27_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2717_right.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571857154715371a2715271765197419731923192a082a04390a9402130321032a721a74093a073807391439043a07287a175a1a971a471a3714371a27197317031))).map Grid.toRows)
private def box27686_27_gram2719_run0 : Option (Grid 12) := box27686_27_gram2719_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2719_run0_eq : (box27686_27_gram2717_right.bind (run row27686Orientation.signs 32 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571857154715371a2715271765197419731923192a082a04390a9402130321032a721a74093a073807391439043a07287a175a1a971a471a3714371a27197317031)) = box27686_27_gram2719_run0 := by decide +kernel

private def box27686_27_gram2719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2719_run0.bind (run row27686Orientation.signs 29 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571))).map Grid.toRows)
private def box27686_27_gram2719_run32 : Option (Grid 12) := box27686_27_gram2719_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2719_run32_eq : (box27686_27_gram2719_run0.bind (run row27686Orientation.signs 29 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571)) = box27686_27_gram2719_run32 := by decide +kernel

private theorem box27686_27_gram2719_run : box27686_27_gram2717_right.bind (run row27686Orientation.signs 61 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571857154715371a2715271765197419731923192a082a04390a9402130321032a721a74093a073807391439043a07287a175a1a971a471a3714371a27197317031) = box27686_27_gram2719_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571857154715371a2715271765197419731923192a082a04390a9402130321032a721a74093a073807391439043a07287a175a1a971a471a3714371a27197317031 box27686_27_gram2719_run0_eq (box27686_27_gram2719_run32_eq)

def box27686_27_gram2719 : Tree 12 := .close 61 0x81628132826182a02130321086b996b821a79675867561758593a27195418621762198a02130321021a76175914376929672615252a1a9719571857154715371a2715271765197419731923192a082a04390a9402130321032a721a74093a073807391439043a07287a175a1a971a471a3714371a27197317031
private theorem box27686_27_gram2719_checked : box27686_27_gram2719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2717_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2719_run (by decide +kernel)

def box27686_27_gram2717 : Tree 12 := .split 2 0x4390a941 1 7 (-34261363488484) box27686_27_gram2718 box27686_27_gram2719
private theorem box27686_27_gram2717_checked : box27686_27_gram2717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2716_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2717_run box27686_27_gram2717_left_eq box27686_27_gram2717_right_eq box27686_27_gram2718_checked box27686_27_gram2719_checked

private def box27686_27_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2716_right.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a2717621a32198302130321021a76175a27176212130321021a77692615252a1a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941))).map Grid.toRows)
private def box27686_27_gram2720_run0 : Option (Grid 12) := box27686_27_gram2720_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2720_run0_eq : (box27686_27_gram2716_right.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a2717621a32198302130321021a76175a27176212130321021a77692615252a1a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941)) = box27686_27_gram2720_run0 := by decide +kernel

private def box27686_27_gram2720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2720_run0.bind (run row27686Orientation.signs 16 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571))).map Grid.toRows)
private def box27686_27_gram2720_run32 : Option (Grid 12) := box27686_27_gram2720_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2720_run32_eq : (box27686_27_gram2720_run0.bind (run row27686Orientation.signs 16 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571)) = box27686_27_gram2720_run32 := by decide +kernel

private theorem box27686_27_gram2720_run : box27686_27_gram2716_right.bind (run row27686Orientation.signs 48 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a2717621a32198302130321021a76175a27176212130321021a77692615252a1a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941) = box27686_27_gram2720_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a2717621a32198302130321021a76175a27176212130321021a77692615252a1a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941 box27686_27_gram2720_run0_eq (box27686_27_gram2720_run32_eq)

def box27686_27_gram2720 : Tree 12 := .close 48 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a2717621a32198302130321021a76175a27176212130321021a77692615252a1a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941
private theorem box27686_27_gram2720_checked : box27686_27_gram2720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2716_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2720_run (by decide +kernel)

def box27686_27_gram2716 : Tree 12 := .split 7 0x2130327032a787a3a072a3717031 1 10 (107299416468302) box27686_27_gram2717 box27686_27_gram2720
private theorem box27686_27_gram2716_checked : box27686_27_gram2716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2715_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2716_run box27686_27_gram2716_left_eq box27686_27_gram2716_right_eq box27686_27_gram2717_checked box27686_27_gram2720_checked

private def box27686_27_gram2721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2715_right.bind (run row27686Orientation.signs 23 0x7692923192a021303210a971a271a94197419731213032109143213032104390213032a74093a073a37143717031))).map Grid.toRows)
private def box27686_27_gram2721_run0 : Option (Grid 12) := box27686_27_gram2721_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2721_run0_eq : (box27686_27_gram2715_right.bind (run row27686Orientation.signs 23 0x7692923192a021303210a971a271a94197419731213032109143213032104390213032a74093a073a37143717031)) = box27686_27_gram2721_run0 := by decide +kernel

private theorem box27686_27_gram2721_run : box27686_27_gram2715_right.bind (run row27686Orientation.signs 23 0x7692923192a021303210a971a271a94197419731213032109143213032104390213032a74093a073a37143717031) = box27686_27_gram2721_run0 :=
  box27686_27_gram2721_run0_eq

private def box27686_27_gram2721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2721_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram2721_left : Option (Grid 12) := box27686_27_gram2721_leftRows.map Grid.ofRows
private theorem box27686_27_gram2721_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2721_run0 0 0 1 10 (107299416468302) false = box27686_27_gram2721_left := by decide +kernel

private def box27686_27_gram2721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2721_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram2721_right : Option (Grid 12) := box27686_27_gram2721_rightRows.map Grid.ofRows
private theorem box27686_27_gram2721_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2721_run0 0 0 1 10 (107299416468302) true = box27686_27_gram2721_right := by decide +kernel

private def box27686_27_gram2722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2721_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a0983081738073615287a175a152a1a271a051))).map Grid.toRows)
private def box27686_27_gram2722_run0 : Option (Grid 12) := box27686_27_gram2722_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2722_run0_eq : (box27686_27_gram2721_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a0983081738073615287a175a152a1a271a051)) = box27686_27_gram2722_run0 := by decide +kernel

private theorem box27686_27_gram2722_run : box27686_27_gram2721_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a0983081738073615287a175a152a1a271a051) = box27686_27_gram2722_run0 :=
  box27686_27_gram2722_run0_eq

def box27686_27_gram2722 : Tree 12 := .close 24 0x98b696758671762186b996b89675867561758593957153718621762182a0983081738073615287a175a152a1a271a051
private theorem box27686_27_gram2722_checked : box27686_27_gram2722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2721_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2722_run (by decide +kernel)

private def box27686_27_gram2723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2721_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_27_gram2723_run0 : Option (Grid 12) := box27686_27_gram2723_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2723_run0_eq : (box27686_27_gram2721_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_27_gram2723_run0 := by decide +kernel

private theorem box27686_27_gram2723_run : box27686_27_gram2721_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_27_gram2723_run0 :=
  box27686_27_gram2723_run0_eq

def box27686_27_gram2723 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_27_gram2723_checked : box27686_27_gram2723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2721_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2723_run (by decide +kernel)

def box27686_27_gram2721 : Tree 12 := .split 23 0x7692923192a021303210a971a271a94197419731213032109143213032104390213032a74093a073a37143717031 1 10 (107299416468302) box27686_27_gram2722 box27686_27_gram2723
private theorem box27686_27_gram2721_checked : box27686_27_gram2721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2715_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2721_run box27686_27_gram2721_left_eq box27686_27_gram2721_right_eq box27686_27_gram2722_checked box27686_27_gram2723_checked

def box27686_27_gram2715 : Tree 12 := .split 10 0xa051974197314031439040939143904350434371 3 7 (126522231169812) box27686_27_gram2716 box27686_27_gram2721
private theorem box27686_27_gram2715_checked : box27686_27_gram2715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2705_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2715_run box27686_27_gram2715_left_eq box27686_27_gram2715_right_eq box27686_27_gram2716_checked box27686_27_gram2721_checked

def box27686_27_gram2705 : Tree 12 := .split 0 0x0 1 7 (-40292642238764) box27686_27_gram2706 box27686_27_gram2715
theorem box27686_27_gram2705_checked : box27686_27_gram2705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2687_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2705_run box27686_27_gram2705_left_eq box27686_27_gram2705_right_eq box27686_27_gram2706_checked box27686_27_gram2715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
