module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram281_right.bind (run row27686Orientation.signs 31 0x75a321737132a371537173212130321075a321737132732121303210217373212130321021732130321021732130321021732130321021733270a3717031))).map Grid.toRows)
private def box27686_11_gram391_run0 : Option (Grid 12) := box27686_11_gram391_run0Rows.map Grid.ofRows
private theorem box27686_11_gram391_run0_eq : (box27686_11_gram281_right.bind (run row27686Orientation.signs 31 0x75a321737132a371537173212130321075a321737132732121303210217373212130321021732130321021732130321021732130321021733270a3717031)) = box27686_11_gram391_run0 := by decide +kernel

private theorem box27686_11_gram391_run : box27686_11_gram281_right.bind (run row27686Orientation.signs 31 0x75a321737132a371537173212130321075a321737132732121303210217373212130321021732130321021732130321021732130321021733270a3717031) = box27686_11_gram391_run0 :=
  box27686_11_gram391_run0_eq

private def box27686_11_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram391_run0 0 0 1 10 (144621465075082) false).map Grid.toRows)
private def box27686_11_gram391_left : Option (Grid 12) := box27686_11_gram391_leftRows.map Grid.ofRows
private theorem box27686_11_gram391_left_eq : splitChild? row27686Orientation.signs box27686_11_gram391_run0 0 0 1 10 (144621465075082) false = box27686_11_gram391_left := by decide +kernel

private def box27686_11_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram391_run0 0 0 1 10 (144621465075082) true).map Grid.toRows)
private def box27686_11_gram391_right : Option (Grid 12) := box27686_11_gram391_rightRows.map Grid.ofRows
private theorem box27686_11_gram391_right_eq : splitChild? row27686Orientation.signs box27686_11_gram391_run0 0 0 1 10 (144621465075082) true = box27686_11_gram391_right := by decide +kernel

private def box27686_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram391_left.bind (run row27686Orientation.signs 9 0x713221303210217387a175a1732121303210))).map Grid.toRows)
private def box27686_11_gram392_run0 : Option (Grid 12) := box27686_11_gram392_run0Rows.map Grid.ofRows
private theorem box27686_11_gram392_run0_eq : (box27686_11_gram391_left.bind (run row27686Orientation.signs 9 0x713221303210217387a175a1732121303210)) = box27686_11_gram392_run0 := by decide +kernel

private theorem box27686_11_gram392_run : box27686_11_gram391_left.bind (run row27686Orientation.signs 9 0x713221303210217387a175a1732121303210) = box27686_11_gram392_run0 :=
  box27686_11_gram392_run0_eq

private def box27686_11_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram392_run0 0 0 3 7 (-7094681871001) false).map Grid.toRows)
private def box27686_11_gram392_left : Option (Grid 12) := box27686_11_gram392_leftRows.map Grid.ofRows
private theorem box27686_11_gram392_left_eq : splitChild? row27686Orientation.signs box27686_11_gram392_run0 0 0 3 7 (-7094681871001) false = box27686_11_gram392_left := by decide +kernel

private def box27686_11_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram392_run0 0 0 3 7 (-7094681871001) true).map Grid.toRows)
private def box27686_11_gram392_right : Option (Grid 12) := box27686_11_gram392_rightRows.map Grid.ofRows
private theorem box27686_11_gram392_right_eq : splitChild? row27686Orientation.signs box27686_11_gram392_run0 0 0 3 7 (-7094681871001) true = box27686_11_gram392_right := by decide +kernel

private def box27686_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram392_left.bind (run row27686Orientation.signs 32 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a587a375a3a27382732173a65363527132a3715371437173212130632032104375957487a375a3527321736072713275a15471a371537197317031732121303210))).map Grid.toRows)
private def box27686_11_gram393_run0 : Option (Grid 12) := box27686_11_gram393_run0Rows.map Grid.ofRows
private theorem box27686_11_gram393_run0_eq : (box27686_11_gram392_left.bind (run row27686Orientation.signs 32 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a587a375a3a27382732173a65363527132a3715371437173212130632032104375957487a375a3527321736072713275a15471a371537197317031732121303210)) = box27686_11_gram393_run0 := by decide +kernel

private def box27686_11_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram393_run0.bind (run row27686Orientation.signs 32 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a5))).map Grid.toRows)
private def box27686_11_gram393_run32 : Option (Grid 12) := box27686_11_gram393_run32Rows.map Grid.ofRows
private theorem box27686_11_gram393_run32_eq : (box27686_11_gram393_run0.bind (run row27686Orientation.signs 32 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a5)) = box27686_11_gram393_run32 := by decide +kernel

private def box27686_11_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram393_run32.bind (run row27686Orientation.signs 25 0x7641762164906190645021309610321096b898b6617575a32173607276327132967164719731703140318621762173216321))).map Grid.toRows)
private def box27686_11_gram393_run64 : Option (Grid 12) := box27686_11_gram393_run64Rows.map Grid.ofRows
private theorem box27686_11_gram393_run64_eq : (box27686_11_gram393_run32.bind (run row27686Orientation.signs 25 0x7641762164906190645021309610321096b898b6617575a32173607276327132967164719731703140318621762173216321)) = box27686_11_gram393_run64 := by decide +kernel

private theorem box27686_11_gram393_run : box27686_11_gram392_left.bind (run row27686Orientation.signs 89 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a587a375a3a27382732173a65363527132a3715371437173212130632032104375957487a375a3527321736072713275a15471a371537197317031732121303210) = box27686_11_gram393_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a587a375a3a27382732173a65363527132a3715371437173212130632032104375957487a375a3527321736072713275a15471a371537197317031732121303210 box27686_11_gram393_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a5 box27686_11_gram393_run32_eq (box27686_11_gram393_run64_eq))

def box27686_11_gram393 : Tree 12 := .close 89 0x7641762164906190645021309610321096b898b6617575a321736072763271329671647197317031403186217621732163215021984091402130321061a58493827352732173807398539543914384327132703285715471a3715371437182714271423170314031a62173212130321061a587a375a3a27382732173a65363527132a3715371437173212130632032104375957487a375a3527321736072713275a15471a371537197317031732121303210
private theorem box27686_11_gram393_checked : box27686_11_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram392_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram393_run (by decide +kernel)

private def box27686_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram392_right.bind (run row27686Orientation.signs 32 0x61a587a3a27371327032a371a62121303210217371322130321061a5a97421739731a6212130321061a5a2732173a65363522130321043a7527321736372a471))).map Grid.toRows)
private def box27686_11_gram394_run0 : Option (Grid 12) := box27686_11_gram394_run0Rows.map Grid.ofRows
private theorem box27686_11_gram394_run0_eq : (box27686_11_gram392_right.bind (run row27686Orientation.signs 32 0x61a587a3a27371327032a371a62121303210217371322130321061a5a97421739731a6212130321061a5a2732173a65363522130321043a7527321736372a471)) = box27686_11_gram394_run0 := by decide +kernel

private theorem box27686_11_gram394_run : box27686_11_gram392_right.bind (run row27686Orientation.signs 32 0x61a587a3a27371327032a371a62121303210217371322130321061a5a97421739731a6212130321061a5a2732173a65363522130321043a7527321736372a471) = box27686_11_gram394_run0 :=
  box27686_11_gram394_run0_eq

private def box27686_11_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram394_run0 0 0 1 10 (128692754362447) false).map Grid.toRows)
private def box27686_11_gram394_left : Option (Grid 12) := box27686_11_gram394_leftRows.map Grid.ofRows
private theorem box27686_11_gram394_left_eq : splitChild? row27686Orientation.signs box27686_11_gram394_run0 0 0 1 10 (128692754362447) false = box27686_11_gram394_left := by decide +kernel

private def box27686_11_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram394_run0 0 0 1 10 (128692754362447) true).map Grid.toRows)
private def box27686_11_gram394_right : Option (Grid 12) := box27686_11_gram394_rightRows.map Grid.ofRows
private theorem box27686_11_gram394_right_eq : splitChild? row27686Orientation.signs box27686_11_gram394_run0 0 0 1 10 (128692754362447) true = box27686_11_gram394_right := by decide +kernel

private def box27686_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram394_left.bind (run row27686Orientation.signs 3 0x61a575a1a621))).map Grid.toRows)
private def box27686_11_gram395_run0 : Option (Grid 12) := box27686_11_gram395_run0Rows.map Grid.ofRows
private theorem box27686_11_gram395_run0_eq : (box27686_11_gram394_left.bind (run row27686Orientation.signs 3 0x61a575a1a621)) = box27686_11_gram395_run0 := by decide +kernel

private theorem box27686_11_gram395_run : box27686_11_gram394_left.bind (run row27686Orientation.signs 3 0x61a575a1a621) = box27686_11_gram395_run0 :=
  box27686_11_gram395_run0_eq

private def box27686_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram395_run0 0 0 1 7 (-52647809707021) false).map Grid.toRows)
private def box27686_11_gram395_left : Option (Grid 12) := box27686_11_gram395_leftRows.map Grid.ofRows
private theorem box27686_11_gram395_left_eq : splitChild? row27686Orientation.signs box27686_11_gram395_run0 0 0 1 7 (-52647809707021) false = box27686_11_gram395_left := by decide +kernel

private def box27686_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram395_run0 0 0 1 7 (-52647809707021) true).map Grid.toRows)
private def box27686_11_gram395_right : Option (Grid 12) := box27686_11_gram395_rightRows.map Grid.ofRows
private theorem box27686_11_gram395_right_eq : splitChild? row27686Orientation.signs box27686_11_gram395_run0 0 0 1 7 (-52647809707021) true = box27686_11_gram395_right := by decide +kernel

private def box27686_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram395_left.bind (run row27686Orientation.signs 26 0xa94098b695745471a051503186215021961082618621602161a54031a6218573a27382735273914387a175a1a471a37153714371))).map Grid.toRows)
private def box27686_11_gram396_run0 : Option (Grid 12) := box27686_11_gram396_run0Rows.map Grid.ofRows
private theorem box27686_11_gram396_run0_eq : (box27686_11_gram395_left.bind (run row27686Orientation.signs 26 0xa94098b695745471a051503186215021961082618621602161a54031a6218573a27382735273914387a175a1a471a37153714371)) = box27686_11_gram396_run0 := by decide +kernel

private theorem box27686_11_gram396_run : box27686_11_gram395_left.bind (run row27686Orientation.signs 26 0xa94098b695745471a051503186215021961082618621602161a54031a6218573a27382735273914387a175a1a471a37153714371) = box27686_11_gram396_run0 :=
  box27686_11_gram396_run0_eq

private def box27686_11_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram396_run0 0 0 3 7 (3392447598769) false).map Grid.toRows)
private def box27686_11_gram396_left : Option (Grid 12) := box27686_11_gram396_leftRows.map Grid.ofRows
private theorem box27686_11_gram396_left_eq : splitChild? row27686Orientation.signs box27686_11_gram396_run0 0 0 3 7 (3392447598769) false = box27686_11_gram396_left := by decide +kernel

private def box27686_11_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram396_run0 0 0 3 7 (3392447598769) true).map Grid.toRows)
private def box27686_11_gram396_right : Option (Grid 12) := box27686_11_gram396_rightRows.map Grid.ofRows
private theorem box27686_11_gram396_right_eq : splitChild? row27686Orientation.signs box27686_11_gram396_run0 0 0 3 7 (3392447598769) true = box27686_11_gram396_right := by decide +kernel

private def box27686_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram396_left.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a983857385715371a6216321a940984021309610321084a787a375a390a380a38493a983a2732173a07380739853954391437032a371537143717031))).map Grid.toRows)
private def box27686_11_gram397_run0 : Option (Grid 12) := box27686_11_gram397_run0Rows.map Grid.ofRows
private theorem box27686_11_gram397_run0_eq : (box27686_11_gram396_left.bind (run row27686Orientation.signs 32 0x63a996b898b686a5a983857385715371a6216321a940984021309610321084a787a375a390a380a38493a983a2732173a07380739853954391437032a371537143717031)) = box27686_11_gram397_run0 := by decide +kernel

private def box27686_11_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram397_run0.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_11_gram397_run32 : Option (Grid 12) := box27686_11_gram397_run32Rows.map Grid.ofRows
private theorem box27686_11_gram397_run32_eq : (box27686_11_gram397_run0.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_11_gram397_run32 := by decide +kernel

private theorem box27686_11_gram397_run : box27686_11_gram396_left.bind (run row27686Orientation.signs 34 0x63a996b898b686a5a983857385715371a6216321a940984021309610321084a787a375a390a380a38493a983a2732173a07380739853954391437032a371537143717031) = box27686_11_gram397_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63a996b898b686a5a983857385715371a6216321a940984021309610321084a787a375a390a380a38493a983a2732173a07380739853954391437032a371537143717031 box27686_11_gram397_run0_eq (box27686_11_gram397_run32_eq)

def box27686_11_gram397 : Tree 12 := .close 34 0x63a996b898b686a5a983857385715371a6216321a940984021309610321084a787a375a390a380a38493a983a2732173a07380739853954391437032a371537143717031
private theorem box27686_11_gram397_checked : box27686_11_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram397_run (by decide +kernel)

private def box27686_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram396_right.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a98396719731a62186217621a94098402130321084a797a387a382a390a380a38493a983a27382732173a0738073985395439143a37143717031))).map Grid.toRows)
private def box27686_11_gram398_run0 : Option (Grid 12) := box27686_11_gram398_run0Rows.map Grid.ofRows
private theorem box27686_11_gram398_run0_eq : (box27686_11_gram396_right.bind (run row27686Orientation.signs 32 0x61a996b898b661a5a98396719731a62186217621a94098402130321084a797a387a382a390a380a38493a983a27382732173a0738073985395439143a37143717031)) = box27686_11_gram398_run0 := by decide +kernel

private def box27686_11_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram398_run0.bind (run row27686Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box27686_11_gram398_run32 : Option (Grid 12) := box27686_11_gram398_run32Rows.map Grid.ofRows
private theorem box27686_11_gram398_run32_eq : (box27686_11_gram398_run0.bind (run row27686Orientation.signs 1 0x61a9)) = box27686_11_gram398_run32 := by decide +kernel

private theorem box27686_11_gram398_run : box27686_11_gram396_right.bind (run row27686Orientation.signs 33 0x61a996b898b661a5a98396719731a62186217621a94098402130321084a797a387a382a390a380a38493a983a27382732173a0738073985395439143a37143717031) = box27686_11_gram398_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a996b898b661a5a98396719731a62186217621a94098402130321084a797a387a382a390a380a38493a983a27382732173a0738073985395439143a37143717031 box27686_11_gram398_run0_eq (box27686_11_gram398_run32_eq)

def box27686_11_gram398 : Tree 12 := .close 33 0x61a996b898b661a5a98396719731a62186217621a94098402130321084a797a387a382a390a380a38493a983a27382732173a0738073985395439143a37143717031
private theorem box27686_11_gram398_checked : box27686_11_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram398_run (by decide +kernel)

def box27686_11_gram396 : Tree 12 := .split 26 0xa94098b695745471a051503186215021961082618621602161a54031a6218573a27382735273914387a175a1a471a37153714371 3 7 (3392447598769) box27686_11_gram397 box27686_11_gram398
private theorem box27686_11_gram396_checked : box27686_11_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram396_run box27686_11_gram396_left_eq box27686_11_gram396_right_eq box27686_11_gram397_checked box27686_11_gram398_checked

private def box27686_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram395_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132867185715471a371537143717621a321732121307120961032106175957487a375a3a2732173914360727632713275a15471a371637153714371703176217321))).map Grid.toRows)
private def box27686_11_gram399_run0 : Option (Grid 12) := box27686_11_gram399_run0Rows.map Grid.ofRows
private theorem box27686_11_gram399_run0_eq : (box27686_11_gram395_right.bind (run row27686Orientation.signs 32 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132867185715471a371537143717621a321732121307120961032106175957487a375a3a2732173914360727632713275a15471a371637153714371703176217321)) = box27686_11_gram399_run0 := by decide +kernel

private def box27686_11_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram399_run0.bind (run row27686Orientation.signs 26 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132))).map Grid.toRows)
private def box27686_11_gram399_run32 : Option (Grid 12) := box27686_11_gram399_run32Rows.map Grid.ofRows
private theorem box27686_11_gram399_run32_eq : (box27686_11_gram399_run0.bind (run row27686Orientation.signs 26 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132)) = box27686_11_gram399_run32 := by decide +kernel

private theorem box27686_11_gram399_run : box27686_11_gram395_right.bind (run row27686Orientation.signs 58 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132867185715471a371537143717621a321732121307120961032106175957487a375a3a2732173914360727632713275a15471a371637153714371703176217321) = box27686_11_gram399_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132867185715471a371537143717621a321732121307120961032106175957487a375a3a2732173914360727632713275a15471a371637153714371703176217321 box27686_11_gram399_run0_eq (box27686_11_gram399_run32_eq)

def box27686_11_gram399 : Tree 12 := .close 58 0xa273a263a653a382a632537182718261a321732163212130321086b963b9b39898b6617587a375a3a27382732173985395437132867185715471a371537143717621a321732121307120961032106175957487a375a3a2732173914360727632713275a15471a371637153714371703176217321
private theorem box27686_11_gram399_checked : box27686_11_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram395_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram399_run (by decide +kernel)

def box27686_11_gram395 : Tree 12 := .split 3 0x61a575a1a621 1 7 (-52647809707021) box27686_11_gram396 box27686_11_gram399
private theorem box27686_11_gram395_checked : box27686_11_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram395_run box27686_11_gram395_left_eq box27686_11_gram395_right_eq box27686_11_gram396_checked box27686_11_gram399_checked

private def box27686_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram394_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a273647275a1a3714231))).map Grid.toRows)
private def box27686_11_gram400_run0 : Option (Grid 12) := box27686_11_gram400_run0Rows.map Grid.ofRows
private theorem box27686_11_gram400_run0_eq : (box27686_11_gram394_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a273647275a1a3714231)) = box27686_11_gram400_run0 := by decide +kernel

private theorem box27686_11_gram400_run : box27686_11_gram394_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a273647275a1a3714231) = box27686_11_gram400_run0 :=
  box27686_11_gram400_run0_eq

private def box27686_11_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram400_run0 0 0 1 7 (-52647809707021) false).map Grid.toRows)
private def box27686_11_gram400_left : Option (Grid 12) := box27686_11_gram400_leftRows.map Grid.ofRows
private theorem box27686_11_gram400_left_eq : splitChild? row27686Orientation.signs box27686_11_gram400_run0 0 0 1 7 (-52647809707021) false = box27686_11_gram400_left := by decide +kernel

private def box27686_11_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram400_run0 0 0 1 7 (-52647809707021) true).map Grid.toRows)
private def box27686_11_gram400_right : Option (Grid 12) := box27686_11_gram400_rightRows.map Grid.ofRows
private theorem box27686_11_gram400_right_eq : splitChild? row27686Orientation.signs box27686_11_gram400_run0 0 0 1 7 (-52647809707021) true = box27686_11_gram400_right := by decide +kernel

private def box27686_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram400_left.bind (run row27686Orientation.signs 16 0x607282618621602161a58273a621957487a3a27364a1a4715471a37153717621))).map Grid.toRows)
private def box27686_11_gram401_run0 : Option (Grid 12) := box27686_11_gram401_run0Rows.map Grid.ofRows
private theorem box27686_11_gram401_run0_eq : (box27686_11_gram400_left.bind (run row27686Orientation.signs 16 0x607282618621602161a58273a621957487a3a27364a1a4715471a37153717621)) = box27686_11_gram401_run0 := by decide +kernel

private theorem box27686_11_gram401_run : box27686_11_gram400_left.bind (run row27686Orientation.signs 16 0x607282618621602161a58273a621957487a3a27364a1a4715471a37153717621) = box27686_11_gram401_run0 :=
  box27686_11_gram401_run0_eq

private def box27686_11_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram401_run0 0 0 3 7 (3392447598769) false).map Grid.toRows)
private def box27686_11_gram401_left : Option (Grid 12) := box27686_11_gram401_leftRows.map Grid.ofRows
private theorem box27686_11_gram401_left_eq : splitChild? row27686Orientation.signs box27686_11_gram401_run0 0 0 3 7 (3392447598769) false = box27686_11_gram401_left := by decide +kernel

private def box27686_11_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram401_run0 0 0 3 7 (3392447598769) true).map Grid.toRows)
private def box27686_11_gram401_right : Option (Grid 12) := box27686_11_gram401_rightRows.map Grid.ofRows
private theorem box27686_11_gram401_right_eq : splitChild? row27686Orientation.signs box27686_11_gram401_run0 0 0 3 7 (3392447598769) true = box27686_11_gram401_right := by decide +kernel

private def box27686_11_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram401_left.bind (run row27686Orientation.signs 15 0x326563946493527364717621632121309610321021739143607270324371))).map Grid.toRows)
private def box27686_11_gram402_run0 : Option (Grid 12) := box27686_11_gram402_run0Rows.map Grid.ofRows
private theorem box27686_11_gram402_run0_eq : (box27686_11_gram401_left.bind (run row27686Orientation.signs 15 0x326563946493527364717621632121309610321021739143607270324371)) = box27686_11_gram402_run0 := by decide +kernel

private theorem box27686_11_gram402_run : box27686_11_gram401_left.bind (run row27686Orientation.signs 15 0x326563946493527364717621632121309610321021739143607270324371) = box27686_11_gram402_run0 :=
  box27686_11_gram402_run0_eq

def box27686_11_gram402 : Tree 12 := .close 15 0x326563946493527364717621632121309610321021739143607270324371
private theorem box27686_11_gram402_checked : box27686_11_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram402_run (by decide +kernel)

private def box27686_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram401_right.bind (run row27686Orientation.signs 30 0x765475a364937653a382763264718261632186b963b9b39898b661a5985395435471a621862121309610321075a38573a273827321739143a3714371))).map Grid.toRows)
private def box27686_11_gram403_run0 : Option (Grid 12) := box27686_11_gram403_run0Rows.map Grid.ofRows
private theorem box27686_11_gram403_run0_eq : (box27686_11_gram401_right.bind (run row27686Orientation.signs 30 0x765475a364937653a382763264718261632186b963b9b39898b661a5985395435471a621862121309610321075a38573a273827321739143a3714371)) = box27686_11_gram403_run0 := by decide +kernel

private theorem box27686_11_gram403_run : box27686_11_gram401_right.bind (run row27686Orientation.signs 30 0x765475a364937653a382763264718261632186b963b9b39898b661a5985395435471a621862121309610321075a38573a273827321739143a3714371) = box27686_11_gram403_run0 :=
  box27686_11_gram403_run0_eq

def box27686_11_gram403 : Tree 12 := .close 30 0x765475a364937653a382763264718261632186b963b9b39898b661a5985395435471a621862121309610321075a38573a273827321739143a3714371
private theorem box27686_11_gram403_checked : box27686_11_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram403_run (by decide +kernel)

def box27686_11_gram401 : Tree 12 := .split 16 0x607282618621602161a58273a621957487a3a27364a1a4715471a37153717621 3 7 (3392447598769) box27686_11_gram402 box27686_11_gram403
private theorem box27686_11_gram401_checked : box27686_11_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram401_run box27686_11_gram401_left_eq box27686_11_gram401_right_eq box27686_11_gram402_checked box27686_11_gram403_checked

private def box27686_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram400_right.bind (run row27686Orientation.signs 28 0x326563946493527364719610321043a764756375617575a32173914363726072763264327132a4715471a371637153714371703176217321))).map Grid.toRows)
private def box27686_11_gram404_run0 : Option (Grid 12) := box27686_11_gram404_run0Rows.map Grid.ofRows
private theorem box27686_11_gram404_run0_eq : (box27686_11_gram400_right.bind (run row27686Orientation.signs 28 0x326563946493527364719610321043a764756375617575a32173914363726072763264327132a4715471a371637153714371703176217321)) = box27686_11_gram404_run0 := by decide +kernel

private theorem box27686_11_gram404_run : box27686_11_gram400_right.bind (run row27686Orientation.signs 28 0x326563946493527364719610321043a764756375617575a32173914363726072763264327132a4715471a371637153714371703176217321) = box27686_11_gram404_run0 :=
  box27686_11_gram404_run0_eq

def box27686_11_gram404 : Tree 12 := .close 28 0x326563946493527364719610321043a764756375617575a32173914363726072763264327132a4715471a371637153714371703176217321
private theorem box27686_11_gram404_checked : box27686_11_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram400_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram404_run (by decide +kernel)

def box27686_11_gram400 : Tree 12 := .split 8 0x61a5a62161a5a273647275a1a3714231 1 7 (-52647809707021) box27686_11_gram401 box27686_11_gram404
private theorem box27686_11_gram400_checked : box27686_11_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram400_run box27686_11_gram400_left_eq box27686_11_gram400_right_eq box27686_11_gram401_checked box27686_11_gram404_checked

def box27686_11_gram394 : Tree 12 := .split 32 0x61a587a3a27371327032a371a62121303210217371322130321061a5a97421739731a6212130321061a5a2732173a65363522130321043a7527321736372a471 1 10 (128692754362447) box27686_11_gram395 box27686_11_gram400
private theorem box27686_11_gram394_checked : box27686_11_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram392_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram394_run box27686_11_gram394_left_eq box27686_11_gram394_right_eq box27686_11_gram395_checked box27686_11_gram400_checked

def box27686_11_gram392 : Tree 12 := .split 9 0x713221303210217387a175a1732121303210 3 7 (-7094681871001) box27686_11_gram393 box27686_11_gram394
private theorem box27686_11_gram392_checked : box27686_11_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram391_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram392_run box27686_11_gram392_left_eq box27686_11_gram392_right_eq box27686_11_gram393_checked box27686_11_gram394_checked

private def box27686_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram391_right.bind (run row27686Orientation.signs 28 0x6352537175a352a3a2735273a1736372a371537195417321923021303210a97475a32173713254a1a4715471a37153719731732121303210))).map Grid.toRows)
private def box27686_11_gram405_run0 : Option (Grid 12) := box27686_11_gram405_run0Rows.map Grid.ofRows
private theorem box27686_11_gram405_run0_eq : (box27686_11_gram391_right.bind (run row27686Orientation.signs 28 0x6352537175a352a3a2735273a1736372a371537195417321923021303210a97475a32173713254a1a4715471a37153719731732121303210)) = box27686_11_gram405_run0 := by decide +kernel

private theorem box27686_11_gram405_run : box27686_11_gram391_right.bind (run row27686Orientation.signs 28 0x6352537175a352a3a2735273a1736372a371537195417321923021303210a97475a32173713254a1a4715471a37153719731732121303210) = box27686_11_gram405_run0 :=
  box27686_11_gram405_run0_eq

private def box27686_11_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram405_run0 0 0 3 7 (-7094681871001) false).map Grid.toRows)
private def box27686_11_gram405_left : Option (Grid 12) := box27686_11_gram405_leftRows.map Grid.ofRows
private theorem box27686_11_gram405_left_eq : splitChild? row27686Orientation.signs box27686_11_gram405_run0 0 0 3 7 (-7094681871001) false = box27686_11_gram405_left := by decide +kernel

private def box27686_11_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram405_run0 0 0 3 7 (-7094681871001) true).map Grid.toRows)
private def box27686_11_gram405_right : Option (Grid 12) := box27686_11_gram405_rightRows.map Grid.ofRows
private theorem box27686_11_gram405_right_eq : splitChild? row27686Orientation.signs box27686_11_gram405_run0 0 0 3 7 (-7094681871001) true = box27686_11_gram405_right := by decide +kernel

private def box27686_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram405_left.bind (run row27686Orientation.signs 32 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372607263527632713270325471a37153714371a031703176217321a9402130321061a5437575a352a371a3a273a1732173a073a65376a2a471a3715371a0317031))).map Grid.toRows)
private def box27686_11_gram406_run0 : Option (Grid 12) := box27686_11_gram406_run0Rows.map Grid.ofRows
private theorem box27686_11_gram406_run0_eq : (box27686_11_gram405_left.bind (run row27686Orientation.signs 32 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372607263527632713270325471a37153714371a031703176217321a9402130321061a5437575a352a371a3a273a1732173a073a65376a2a471a3715371a0317031)) = box27686_11_gram406_run0 := by decide +kernel

private def box27686_11_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram406_run0.bind (run row27686Orientation.signs 20 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372))).map Grid.toRows)
private def box27686_11_gram406_run32 : Option (Grid 12) := box27686_11_gram406_run32Rows.map Grid.ofRows
private theorem box27686_11_gram406_run32_eq : (box27686_11_gram406_run0.bind (run row27686Orientation.signs 20 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372)) = box27686_11_gram406_run32 := by decide +kernel

private theorem box27686_11_gram406_run : box27686_11_gram405_left.bind (run row27686Orientation.signs 52 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372607263527632713270325471a37153714371a031703176217321a9402130321061a5437575a352a371a3a273a1732173a073a65376a2a471a3715371a0317031) = box27686_11_gram406_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372607263527632713270325471a37153714371a031703176217321a9402130321061a5437575a352a371a3a273a1732173a073a65376a2a471a3715371a0317031 box27686_11_gram406_run0_eq (box27686_11_gram406_run32_eq)

def box27686_11_gram406 : Tree 12 := .close 52 0x76536372769153719761974176219160961061a5607575a390a3a673a1735073a953954391436372607263527632713270325471a37153714371a031703176217321a9402130321061a5437575a352a371a3a273a1732173a073a65376a2a471a3715371a0317031
private theorem box27686_11_gram406_checked : box27686_11_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram406_run (by decide +kernel)

private def box27686_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram405_right.bind (run row27686Orientation.signs 32 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a27352732173a1327132a471a37153714371a62176212130321043a761a575a3a2732173a1327132a37153712130321075a3a27321737132213032102173a6537653))).map Grid.toRows)
private def box27686_11_gram407_run0 : Option (Grid 12) := box27686_11_gram407_run0Rows.map Grid.ofRows
private theorem box27686_11_gram407_run0_eq : (box27686_11_gram405_right.bind (run row27686Orientation.signs 32 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a27352732173a1327132a471a37153714371a62176212130321043a761a575a3a2732173a1327132a37153712130321075a3a27321737132213032102173a6537653)) = box27686_11_gram407_run0 := by decide +kernel

private def box27686_11_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram407_run0.bind (run row27686Orientation.signs 23 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a273))).map Grid.toRows)
private def box27686_11_gram407_run32 : Option (Grid 12) := box27686_11_gram407_run32Rows.map Grid.ofRows
private theorem box27686_11_gram407_run32_eq : (box27686_11_gram407_run0.bind (run row27686Orientation.signs 23 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a273)) = box27686_11_gram407_run32 := by decide +kernel

private theorem box27686_11_gram407_run : box27686_11_gram405_right.bind (run row27686Orientation.signs 55 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a27352732173a1327132a471a37153714371a62176212130321043a761a575a3a2732173a1327132a37153712130321075a3a27321737132213032102173a6537653) = box27686_11_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a27352732173a1327132a471a37153714371a62176212130321043a761a575a3a2732173a1327132a37153712130321075a3a27321737132213032102173a6537653 box27686_11_gram407_run0_eq (box27686_11_gram407_run32_eq)

private def box27686_11_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram407_run32 0 0 1 7 (-52647809707021) false).map Grid.toRows)
private def box27686_11_gram407_left : Option (Grid 12) := box27686_11_gram407_leftRows.map Grid.ofRows
private theorem box27686_11_gram407_left_eq : splitChild? row27686Orientation.signs box27686_11_gram407_run32 0 0 1 7 (-52647809707021) false = box27686_11_gram407_left := by decide +kernel

private def box27686_11_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram407_run32 0 0 1 7 (-52647809707021) true).map Grid.toRows)
private def box27686_11_gram407_right : Option (Grid 12) := box27686_11_gram407_rightRows.map Grid.ofRows
private theorem box27686_11_gram407_right_eq : splitChild? row27686Orientation.signs box27686_11_gram407_run32 0 0 1 7 (-52647809707021) true = box27686_11_gram407_right := by decide +kernel

private def box27686_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram407_left.bind (run row27686Orientation.signs 32 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a38273985395439143763282a18571a471647140316021a940961043a763756175957487a375a3a273a173a073914376326432a4715471a371537143714271423170317621))).map Grid.toRows)
private def box27686_11_gram408_run0 : Option (Grid 12) := box27686_11_gram408_run0Rows.map Grid.ofRows
private theorem box27686_11_gram408_run0_eq : (box27686_11_gram407_left.bind (run row27686Orientation.signs 32 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a38273985395439143763282a18571a471647140316021a940961043a763756175957487a375a3a273a173a073914376326432a4715471a371537143714271423170317621)) = box27686_11_gram408_run0 := by decide +kernel

private def box27686_11_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram408_run0.bind (run row27686Orientation.signs 18 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a382739853))).map Grid.toRows)
private def box27686_11_gram408_run32 : Option (Grid 12) := box27686_11_gram408_run32Rows.map Grid.ofRows
private theorem box27686_11_gram408_run32_eq : (box27686_11_gram408_run0.bind (run row27686Orientation.signs 18 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a382739853)) = box27686_11_gram408_run32 := by decide +kernel

private theorem box27686_11_gram408_run : box27686_11_gram407_left.bind (run row27686Orientation.signs 50 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a38273985395439143763282a18571a471647140316021a940961043a763756175957487a375a3a273a173a073914376326432a4715471a371537143714271423170317621) = box27686_11_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a38273985395439143763282a18571a471647140316021a940961043a763756175957487a375a3a273a173a073914376326432a4715471a371537143714271423170317621 box27686_11_gram408_run0_eq (box27686_11_gram408_run32_eq)

def box27686_11_gram408 : Tree 12 := .close 50 0x32656394649352736492647163b9b39898b692a38621a94096106175609490a38273985395439143763282a18571a471647140316021a940961043a763756175957487a375a3a273a173a073914376326432a4715471a371537143714271423170317621
private theorem box27686_11_gram408_checked : box27686_11_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram408_run (by decide +kernel)

private def box27686_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram407_right.bind (run row27686Orientation.signs 32 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b37563756175b79496a375a392a352a390a3b783a27352732173a073a65391436372607276326432713287a15471a37163715371437142317031403176217321a9409610))).map Grid.toRows)
private def box27686_11_gram409_run0 : Option (Grid 12) := box27686_11_gram409_run0Rows.map Grid.ofRows
private theorem box27686_11_gram409_run0_eq : (box27686_11_gram407_right.bind (run row27686Orientation.signs 32 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b37563756175b79496a375a392a352a390a3b783a27352732173a073a65391436372607276326432713287a15471a37163715371437142317031403176217321a9409610)) = box27686_11_gram409_run0 := by decide +kernel

private def box27686_11_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram409_run0.bind (run row27686Orientation.signs 21 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b3756375))).map Grid.toRows)
private def box27686_11_gram409_run32 : Option (Grid 12) := box27686_11_gram409_run32Rows.map Grid.ofRows
private theorem box27686_11_gram409_run32_eq : (box27686_11_gram409_run0.bind (run row27686Orientation.signs 21 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b3756375)) = box27686_11_gram409_run32 := by decide +kernel

private theorem box27686_11_gram409_run : box27686_11_gram407_right.bind (run row27686Orientation.signs 53 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b37563756175b79496a375a392a352a390a3b783a27352732173a073a65391436372607276326432713287a15471a37163715371437142317031403176217321a9409610) = box27686_11_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b37563756175b79496a375a392a352a390a3b783a27352732173a073a65391436372607276326432713287a15471a37163715371437142317031403176217321a9409610 box27686_11_gram409_run0_eq (box27686_11_gram409_run32_eq)

def box27686_11_gram409 : Tree 12 := .close 53 0x4193916396539643954395626132547153714371436164909160213071209610321063b96475b37563756175b79496a375a392a352a390a3b783a27352732173a073a65391436372607276326432713287a15471a37163715371437142317031403176217321a9409610
private theorem box27686_11_gram409_checked : box27686_11_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram409_run (by decide +kernel)

def box27686_11_gram407 : Tree 12 := .split 55 0x2173a0739143a132713270324371a0517031602150212130321061a54031a6212130321043a761a5637575a3a27352732173a1327132a471a37153714371a62176212130321043a761a575a3a2732173a1327132a37153712130321075a3a27321737132213032102173a6537653 1 7 (-52647809707021) box27686_11_gram408 box27686_11_gram409
private theorem box27686_11_gram407_checked : box27686_11_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram407_run box27686_11_gram407_left_eq box27686_11_gram407_right_eq box27686_11_gram408_checked box27686_11_gram409_checked

def box27686_11_gram405 : Tree 12 := .split 28 0x6352537175a352a3a2735273a1736372a371537195417321923021303210a97475a32173713254a1a4715471a37153719731732121303210 3 7 (-7094681871001) box27686_11_gram406 box27686_11_gram407
private theorem box27686_11_gram405_checked : box27686_11_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram405_run box27686_11_gram405_left_eq box27686_11_gram405_right_eq box27686_11_gram406_checked box27686_11_gram407_checked

def box27686_11_gram391 : Tree 12 := .split 31 0x75a321737132a371537173212130321075a321737132732121303210217373212130321021732130321021732130321021732130321021733270a3717031 1 10 (144621465075082) box27686_11_gram392 box27686_11_gram405
theorem box27686_11_gram391_checked : box27686_11_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram391_run box27686_11_gram391_left_eq box27686_11_gram391_right_eq box27686_11_gram392_checked box27686_11_gram405_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
