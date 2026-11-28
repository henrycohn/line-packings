module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_3_gram104_run : box12112_3_gram103_left.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram103_left :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram103_left

private def box12112_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_left 0 0 2 3 (46295951994433) false).map Grid.toRows)
private def box12112_3_gram104_left : Option (Grid 12) := box12112_3_gram104_leftRows.map Grid.ofRows
private theorem box12112_3_gram104_left_eq : splitChild? row12112Orientation.signs box12112_3_gram103_left 0 0 2 3 (46295951994433) false = box12112_3_gram104_left := by decide +kernel

private def box12112_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram103_left 0 0 2 3 (46295951994433) true).map Grid.toRows)
private def box12112_3_gram104_right : Option (Grid 12) := box12112_3_gram104_rightRows.map Grid.ofRows
private theorem box12112_3_gram104_right_eq : splitChild? row12112Orientation.signs box12112_3_gram103_left 0 0 2 3 (46295951994433) true = box12112_3_gram104_right := by decide +kernel

private def box12112_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram104_left.bind (run row12112Orientation.signs 3 0x728386322130))).map Grid.toRows)
private def box12112_3_gram105_run0 : Option (Grid 12) := box12112_3_gram105_run0Rows.map Grid.ofRows
private theorem box12112_3_gram105_run0_eq : (box12112_3_gram104_left.bind (run row12112Orientation.signs 3 0x728386322130)) = box12112_3_gram105_run0 := by decide +kernel

private theorem box12112_3_gram105_run : box12112_3_gram104_left.bind (run row12112Orientation.signs 3 0x728386322130) = box12112_3_gram105_run0 :=
  box12112_3_gram105_run0_eq

private def box12112_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram105_run0 0 0 3 6 (-13577571635840) false).map Grid.toRows)
private def box12112_3_gram105_left : Option (Grid 12) := box12112_3_gram105_leftRows.map Grid.ofRows
private theorem box12112_3_gram105_left_eq : splitChild? row12112Orientation.signs box12112_3_gram105_run0 0 0 3 6 (-13577571635840) false = box12112_3_gram105_left := by decide +kernel

private def box12112_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram105_run0 0 0 3 6 (-13577571635840) true).map Grid.toRows)
private def box12112_3_gram105_right : Option (Grid 12) := box12112_3_gram105_rightRows.map Grid.ofRows
private theorem box12112_3_gram105_right_eq : splitChild? row12112Orientation.signs box12112_3_gram105_run0 0 0 3 6 (-13577571635840) true = box12112_3_gram105_right := by decide +kernel

private def box12112_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram105_left.bind (run row12112Orientation.signs 5 0x92717683867372638632))).map Grid.toRows)
private def box12112_3_gram106_run0 : Option (Grid 12) := box12112_3_gram106_run0Rows.map Grid.ofRows
private theorem box12112_3_gram106_run0_eq : (box12112_3_gram105_left.bind (run row12112Orientation.signs 5 0x92717683867372638632)) = box12112_3_gram106_run0 := by decide +kernel

private theorem box12112_3_gram106_run : box12112_3_gram105_left.bind (run row12112Orientation.signs 5 0x92717683867372638632) = box12112_3_gram106_run0 :=
  box12112_3_gram106_run0_eq

private def box12112_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram106_run0 0 0 2 8 (-180863021787638) false).map Grid.toRows)
private def box12112_3_gram106_left : Option (Grid 12) := box12112_3_gram106_leftRows.map Grid.ofRows
private theorem box12112_3_gram106_left_eq : splitChild? row12112Orientation.signs box12112_3_gram106_run0 0 0 2 8 (-180863021787638) false = box12112_3_gram106_left := by decide +kernel

private def box12112_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram106_run0 0 0 2 8 (-180863021787638) true).map Grid.toRows)
private def box12112_3_gram106_right : Option (Grid 12) := box12112_3_gram106_rightRows.map Grid.ofRows
private theorem box12112_3_gram106_right_eq : splitChild? row12112Orientation.signs box12112_3_gram106_run0 0 0 2 8 (-180863021787638) true = box12112_3_gram106_right := by decide +kernel

private def box12112_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram106_left.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032907190317580328021307285936572837563b263a7b295825382917290625062653280327032603232806598b387b89692869285768372839582508286328032))).map Grid.toRows)
private def box12112_3_gram107_run0 : Option (Grid 12) := box12112_3_gram107_run0Rows.map Grid.ofRows
private theorem box12112_3_gram107_run0_eq : (box12112_3_gram106_left.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032907190317580328021307285936572837563b263a7b295825382917290625062653280327032603232806598b387b89692869285768372839582508286328032)) = box12112_3_gram107_run0 := by decide +kernel

private def box12112_3_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram107_run0.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032))).map Grid.toRows)
private def box12112_3_gram107_run32 : Option (Grid 12) := box12112_3_gram107_run32Rows.map Grid.ofRows
private theorem box12112_3_gram107_run32_eq : (box12112_3_gram107_run0.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032)) = box12112_3_gram107_run32 := by decide +kernel

private def box12112_3_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram107_run32.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a87590657283))).map Grid.toRows)
private def box12112_3_gram107_run64 : Option (Grid 12) := box12112_3_gram107_run64Rows.map Grid.ofRows
private theorem box12112_3_gram107_run64_eq : (box12112_3_gram107_run32.bind (run row12112Orientation.signs 32 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a87590657283)) = box12112_3_gram107_run64 := by decide +kernel

private def box12112_3_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram107_run64.bind (run row12112Orientation.signs 5 0x851051baa1b7b176b1a5))).map Grid.toRows)
private def box12112_3_gram107_run96 : Option (Grid 12) := box12112_3_gram107_run96Rows.map Grid.ofRows
private theorem box12112_3_gram107_run96_eq : (box12112_3_gram107_run64.bind (run row12112Orientation.signs 5 0x851051baa1b7b176b1a5)) = box12112_3_gram107_run96 := by decide +kernel

private theorem box12112_3_gram107_run : box12112_3_gram106_left.bind (run row12112Orientation.signs 101 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032907190317580328021307285936572837563b263a7b295825382917290625062653280327032603232806598b387b89692869285768372839582508286328032) = box12112_3_gram107_run96 :=
  run_from_eq row12112Orientation.signs 32 69 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032907190317580328021307285936572837563b263a7b295825382917290625062653280327032603232806598b387b89692869285768372839582508286328032 box12112_3_gram107_run0_eq (run_from_eq row12112Orientation.signs 32 37 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032 box12112_3_gram107_run32_eq (run_from_eq row12112Orientation.signs 32 5 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a87590657283 box12112_3_gram107_run64_eq (box12112_3_gram107_run96_eq)))

def box12112_3_gram107 : Tree 12 := .close 101 0x851051baa1b7b176b1a57695b5637163516353825082b372a1728062506276326532b132813261326031a7219580758032802130512065986197b37691767695a2857285a875906572838273b26386535382b37276326532713261328032703260329071a72195807580328021309076a28572857085a875a19472839183b17381327132803270326032907190317580328021307285936572837563b263a7b295825382917290625062653280327032603232806598b387b89692869285768372839582508286328032
private theorem box12112_3_gram107_checked : box12112_3_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram107_run (by decide +kernel)

private def box12112_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram106_right.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_3_gram108_run0 : Option (Grid 12) := box12112_3_gram108_run0Rows.map Grid.ofRows
private theorem box12112_3_gram108_run0_eq : (box12112_3_gram106_right.bind (run row12112Orientation.signs 1 0xa285)) = box12112_3_gram108_run0 := by decide +kernel

private theorem box12112_3_gram108_run : box12112_3_gram106_right.bind (run row12112Orientation.signs 1 0xa285) = box12112_3_gram108_run0 :=
  box12112_3_gram108_run0_eq

private def box12112_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram108_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram108_left : Option (Grid 12) := box12112_3_gram108_leftRows.map Grid.ofRows
private theorem box12112_3_gram108_left_eq : splitChild? row12112Orientation.signs box12112_3_gram108_run0 0 0 2 3 (30756420814440) false = box12112_3_gram108_left := by decide +kernel

private def box12112_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram108_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram108_right : Option (Grid 12) := box12112_3_gram108_rightRows.map Grid.ofRows
private theorem box12112_3_gram108_right_eq : splitChild? row12112Orientation.signs box12112_3_gram108_run0 0 0 2 3 (30756420814440) true = box12112_3_gram108_right := by decide +kernel

private def box12112_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram108_left.bind (run row12112Orientation.signs 12 0x728575327285753251324210728375635162653261322130))).map Grid.toRows)
private def box12112_3_gram109_run0 : Option (Grid 12) := box12112_3_gram109_run0Rows.map Grid.ofRows
private theorem box12112_3_gram109_run0_eq : (box12112_3_gram108_left.bind (run row12112Orientation.signs 12 0x728575327285753251324210728375635162653261322130)) = box12112_3_gram109_run0 := by decide +kernel

private theorem box12112_3_gram109_run : box12112_3_gram108_left.bind (run row12112Orientation.signs 12 0x728575327285753251324210728375635162653261322130) = box12112_3_gram109_run0 :=
  box12112_3_gram109_run0_eq

private def box12112_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram109_run0 0 0 3 6 (-25694478668519) false).map Grid.toRows)
private def box12112_3_gram109_left : Option (Grid 12) := box12112_3_gram109_leftRows.map Grid.ofRows
private theorem box12112_3_gram109_left_eq : splitChild? row12112Orientation.signs box12112_3_gram109_run0 0 0 3 6 (-25694478668519) false = box12112_3_gram109_left := by decide +kernel

private def box12112_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram109_run0 0 0 3 6 (-25694478668519) true).map Grid.toRows)
private def box12112_3_gram109_right : Option (Grid 12) := box12112_3_gram109_rightRows.map Grid.ofRows
private theorem box12112_3_gram109_right_eq : splitChild? row12112Orientation.signs box12112_3_gram109_run0 0 0 3 6 (-25694478668519) true = box12112_3_gram109_right := by decide +kernel

private def box12112_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram109_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_3_gram110_run0 : Option (Grid 12) := box12112_3_gram110_run0Rows.map Grid.ofRows
private theorem box12112_3_gram110_run0_eq : (box12112_3_gram109_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_3_gram110_run0 := by decide +kernel

private theorem box12112_3_gram110_run : box12112_3_gram109_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_3_gram110_run0 :=
  box12112_3_gram110_run0_eq

private def box12112_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram110_run0 0 0 2 8 (-169031155205268) false).map Grid.toRows)
private def box12112_3_gram110_left : Option (Grid 12) := box12112_3_gram110_leftRows.map Grid.ofRows
private theorem box12112_3_gram110_left_eq : splitChild? row12112Orientation.signs box12112_3_gram110_run0 0 0 2 8 (-169031155205268) false = box12112_3_gram110_left := by decide +kernel

private def box12112_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram110_run0 0 0 2 8 (-169031155205268) true).map Grid.toRows)
private def box12112_3_gram110_right : Option (Grid 12) := box12112_3_gram110_rightRows.map Grid.ofRows
private theorem box12112_3_gram110_right_eq : splitChild? row12112Orientation.signs box12112_3_gram110_run0 0 0 2 8 (-169031155205268) true = box12112_3_gram110_right := by decide +kernel

private def box12112_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram110_left.bind (run row12112Orientation.signs 24 0x978340314398917676959365958271329271728597837532713272859365958291727532927192867683728386528632))).map Grid.toRows)
private def box12112_3_gram111_run0 : Option (Grid 12) := box12112_3_gram111_run0Rows.map Grid.ofRows
private theorem box12112_3_gram111_run0_eq : (box12112_3_gram110_left.bind (run row12112Orientation.signs 24 0x978340314398917676959365958271329271728597837532713272859365958291727532927192867683728386528632)) = box12112_3_gram111_run0 := by decide +kernel

private theorem box12112_3_gram111_run : box12112_3_gram110_left.bind (run row12112Orientation.signs 24 0x978340314398917676959365958271329271728597837532713272859365958291727532927192867683728386528632) = box12112_3_gram111_run0 :=
  box12112_3_gram111_run0_eq

private def box12112_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram111_run0 0 0 2 3 (22986655224444) false).map Grid.toRows)
private def box12112_3_gram111_left : Option (Grid 12) := box12112_3_gram111_leftRows.map Grid.ofRows
private theorem box12112_3_gram111_left_eq : splitChild? row12112Orientation.signs box12112_3_gram111_run0 0 0 2 3 (22986655224444) false = box12112_3_gram111_left := by decide +kernel

private def box12112_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram111_run0 0 0 2 3 (22986655224444) true).map Grid.toRows)
private def box12112_3_gram111_right : Option (Grid 12) := box12112_3_gram111_rightRows.map Grid.ofRows
private theorem box12112_3_gram111_right_eq : splitChild? row12112Orientation.signs box12112_3_gram111_run0 0 0 2 3 (22986655224444) true = box12112_3_gram111_right := by decide +kernel

private def box12112_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram111_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582a1729362763275326532713292714361431043986197928691769365a19486937283918353829362865286327632653281327132613292717431403121304310))).map Grid.toRows)
private def box12112_3_gram112_run0 : Option (Grid 12) := box12112_3_gram112_run0Rows.map Grid.ofRows
private theorem box12112_3_gram112_run0_eq : (box12112_3_gram111_left.bind (run row12112Orientation.signs 32 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582a1729362763275326532713292714361431043986197928691769365a19486937283918353829362865286327632653281327132613292717431403121304310)) = box12112_3_gram112_run0 := by decide +kernel

private def box12112_3_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram112_run0.bind (run row12112Orientation.signs 26 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582))).map Grid.toRows)
private def box12112_3_gram112_run32 : Option (Grid 12) := box12112_3_gram112_run32Rows.map Grid.ofRows
private theorem box12112_3_gram112_run32_eq : (box12112_3_gram112_run0.bind (run row12112Orientation.signs 26 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582)) = box12112_3_gram112_run32 := by decide +kernel

private theorem box12112_3_gram112_run : box12112_3_gram111_left.bind (run row12112Orientation.signs 58 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582a1729362763275326532713292714361431043986197928691769365a19486937283918353829362865286327632653281327132613292717431403121304310) = box12112_3_gram112_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582a1729362763275326532713292714361431043986197928691769365a19486937283918353829362865286327632653281327132613292717431403121304310 box12112_3_gram112_run0_eq (box12112_3_gram112_run32_eq)

def box12112_3_gram112 : Tree 12 := .close 58 0x72a4a76474834263a653a253a342a63274326432a3414231a72143214398a3b78496b37676957285936586934263216364539582a1729362763275326532713292714361431043986197928691769365a19486937283918353829362865286327632653281327132613292717431403121304310
private theorem box12112_3_gram112_checked : box12112_3_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram111_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram112_run (by decide +kernel)

private def box12112_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_3_gram113_run0 : Option (Grid 12) := box12112_3_gram113_run0Rows.map Grid.ofRows
private theorem box12112_3_gram113_run0_eq : (box12112_3_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_3_gram113_run0 := by decide +kernel

private theorem box12112_3_gram113_run : box12112_3_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_3_gram113_run0 :=
  box12112_3_gram113_run0_eq

def box12112_3_gram113 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_3_gram113_checked : box12112_3_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram111_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram113_run (by decide +kernel)

def box12112_3_gram111 : Tree 12 := .split 24 0x978340314398917676959365958271329271728597837532713272859365958291727532927192867683728386528632 2 3 (22986655224444) box12112_3_gram112 box12112_3_gram113
private theorem box12112_3_gram111_checked : box12112_3_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram111_run box12112_3_gram111_left_eq box12112_3_gram111_right_eq box12112_3_gram112_checked box12112_3_gram113_checked

private def box12112_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652))).map Grid.toRows)
private def box12112_3_gram114_run0 : Option (Grid 12) := box12112_3_gram114_run0Rows.map Grid.ofRows
private theorem box12112_3_gram114_run0_eq : (box12112_3_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652)) = box12112_3_gram114_run0 := by decide +kernel

private theorem box12112_3_gram114_run : box12112_3_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652) = box12112_3_gram114_run0 :=
  box12112_3_gram114_run0_eq

private def box12112_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram114_run0 0 0 2 3 (22986655224444) false).map Grid.toRows)
private def box12112_3_gram114_left : Option (Grid 12) := box12112_3_gram114_leftRows.map Grid.ofRows
private theorem box12112_3_gram114_left_eq : splitChild? row12112Orientation.signs box12112_3_gram114_run0 0 0 2 3 (22986655224444) false = box12112_3_gram114_left := by decide +kernel

private def box12112_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram114_run0 0 0 2 3 (22986655224444) true).map Grid.toRows)
private def box12112_3_gram114_right : Option (Grid 12) := box12112_3_gram114_rightRows.map Grid.ofRows
private theorem box12112_3_gram114_right_eq : splitChild? row12112Orientation.signs box12112_3_gram114_run0 0 0 2 3 (22986655224444) true = box12112_3_gram114_right := by decide +kernel

private def box12112_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram114_left.bind (run row12112Orientation.signs 25 0xb732b361632161b7b1a5a194b563b2635163b372b172a172917276326532713251329286b276b16576837283863261322130))).map Grid.toRows)
private def box12112_3_gram115_run0 : Option (Grid 12) := box12112_3_gram115_run0Rows.map Grid.ofRows
private theorem box12112_3_gram115_run0_eq : (box12112_3_gram114_left.bind (run row12112Orientation.signs 25 0xb732b361632161b7b1a5a194b563b2635163b372b172a172917276326532713251329286b276b16576837283863261322130)) = box12112_3_gram115_run0 := by decide +kernel

private theorem box12112_3_gram115_run : box12112_3_gram114_left.bind (run row12112Orientation.signs 25 0xb732b361632161b7b1a5a194b563b2635163b372b172a172917276326532713251329286b276b16576837283863261322130) = box12112_3_gram115_run0 :=
  box12112_3_gram115_run0_eq

def box12112_3_gram115 : Tree 12 := .close 25 0xb732b361632161b7b1a5a194b563b2635163b372b172a172917276326532713251329286b276b16576837283863261322130
private theorem box12112_3_gram115_checked : box12112_3_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram115_run (by decide +kernel)

private def box12112_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_3_gram116_run0 : Option (Grid 12) := box12112_3_gram116_run0Rows.map Grid.ofRows
private theorem box12112_3_gram116_run0_eq : (box12112_3_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_3_gram116_run0 := by decide +kernel

private theorem box12112_3_gram116_run : box12112_3_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_3_gram116_run0 :=
  box12112_3_gram116_run0_eq

def box12112_3_gram116 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_3_gram116_checked : box12112_3_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram116_run (by decide +kernel)

def box12112_3_gram114 : Tree 12 := .split 2 0xa2858652 2 3 (22986655224444) box12112_3_gram115 box12112_3_gram116
private theorem box12112_3_gram114_checked : box12112_3_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram114_run box12112_3_gram114_left_eq box12112_3_gram114_right_eq box12112_3_gram115_checked box12112_3_gram116_checked

def box12112_3_gram110 : Tree 12 := .split 1 0x6532 2 8 (-169031155205268) box12112_3_gram111 box12112_3_gram114
private theorem box12112_3_gram110_checked : box12112_3_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram110_run box12112_3_gram110_left_eq box12112_3_gram110_right_eq box12112_3_gram111_checked box12112_3_gram114_checked

private def box12112_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram109_right.bind (run row12112Orientation.signs 4 0x5163506365326132))).map Grid.toRows)
private def box12112_3_gram117_run0 : Option (Grid 12) := box12112_3_gram117_run0Rows.map Grid.ofRows
private theorem box12112_3_gram117_run0_eq : (box12112_3_gram109_right.bind (run row12112Orientation.signs 4 0x5163506365326132)) = box12112_3_gram117_run0 := by decide +kernel

private theorem box12112_3_gram117_run : box12112_3_gram109_right.bind (run row12112Orientation.signs 4 0x5163506365326132) = box12112_3_gram117_run0 :=
  box12112_3_gram117_run0_eq

private def box12112_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram117_run0 0 0 2 8 (-169031155205268) false).map Grid.toRows)
private def box12112_3_gram117_left : Option (Grid 12) := box12112_3_gram117_leftRows.map Grid.ofRows
private theorem box12112_3_gram117_left_eq : splitChild? row12112Orientation.signs box12112_3_gram117_run0 0 0 2 8 (-169031155205268) false = box12112_3_gram117_left := by decide +kernel

private def box12112_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram117_run0 0 0 2 8 (-169031155205268) true).map Grid.toRows)
private def box12112_3_gram117_right : Option (Grid 12) := box12112_3_gram117_rightRows.map Grid.ofRows
private theorem box12112_3_gram117_right_eq : splitChild? row12112Orientation.signs box12112_3_gram117_run0 0 0 2 8 (-169031155205268) true = box12112_3_gram117_right := by decide +kernel

private def box12112_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram117_left.bind (run row12112Orientation.signs 32 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372b263b372b263b372b263b37271327285b263b3727532b263b3729183b263b37672859365763275327285b1659582753292719286768372838163508286528632))).map Grid.toRows)
private def box12112_3_gram118_run0 : Option (Grid 12) := box12112_3_gram118_run0Rows.map Grid.ofRows
private theorem box12112_3_gram118_run0_eq : (box12112_3_gram117_left.bind (run row12112Orientation.signs 32 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372b263b372b263b372b263b37271327285b263b3727532b263b3729183b263b37672859365763275327285b1659582753292719286768372838163508286528632)) = box12112_3_gram118_run0 := by decide +kernel

private def box12112_3_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram118_run0.bind (run row12112Orientation.signs 23 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372))).map Grid.toRows)
private def box12112_3_gram118_run32 : Option (Grid 12) := box12112_3_gram118_run32Rows.map Grid.ofRows
private theorem box12112_3_gram118_run32_eq : (box12112_3_gram118_run0.bind (run row12112Orientation.signs 23 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372)) = box12112_3_gram118_run32 := by decide +kernel

private theorem box12112_3_gram118_run : box12112_3_gram117_left.bind (run row12112Orientation.signs 55 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372b263b372b263b372b263b37271327285b263b3727532b263b3729183b263b37672859365763275327285b1659582753292719286768372838163508286528632) = box12112_3_gram118_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372b263b372b263b372b263b37271327285b263b3727532b263b3729183b263b37672859365763275327285b1659582753292719286768372838163508286528632 box12112_3_gram118_run0_eq (box12112_3_gram118_run32_eq)

private def box12112_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram118_run32 0 0 2 3 (22986655224444) false).map Grid.toRows)
private def box12112_3_gram118_left : Option (Grid 12) := box12112_3_gram118_leftRows.map Grid.ofRows
private theorem box12112_3_gram118_left_eq : splitChild? row12112Orientation.signs box12112_3_gram118_run32 0 0 2 3 (22986655224444) false = box12112_3_gram118_left := by decide +kernel

private def box12112_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram118_run32 0 0 2 3 (22986655224444) true).map Grid.toRows)
private def box12112_3_gram118_right : Option (Grid 12) := box12112_3_gram118_rightRows.map Grid.ofRows
private theorem box12112_3_gram118_right_eq : splitChild? row12112Orientation.signs box12112_3_gram118_run32 0 0 2 3 (22986655224444) true = box12112_3_gram118_right := by decide +kernel

private def box12112_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram118_left.bind (run row12112Orientation.signs 29 0xa052a2b1a0515041403154ba51bab1a5a1949183b563b263516343b25382b372a17293626532b432b13281327132613251329271425121304310))).map Grid.toRows)
private def box12112_3_gram119_run0 : Option (Grid 12) := box12112_3_gram119_run0Rows.map Grid.ofRows
private theorem box12112_3_gram119_run0_eq : (box12112_3_gram118_left.bind (run row12112Orientation.signs 29 0xa052a2b1a0515041403154ba51bab1a5a1949183b563b263516343b25382b372a17293626532b432b13281327132613251329271425121304310)) = box12112_3_gram119_run0 := by decide +kernel

private theorem box12112_3_gram119_run : box12112_3_gram118_left.bind (run row12112Orientation.signs 29 0xa052a2b1a0515041403154ba51bab1a5a1949183b563b263516343b25382b372a17293626532b432b13281327132613251329271425121304310) = box12112_3_gram119_run0 :=
  box12112_3_gram119_run0_eq

def box12112_3_gram119 : Tree 12 := .close 29 0xa052a2b1a0515041403154ba51bab1a5a1949183b563b263516343b25382b372a17293626532b432b13281327132613251329271425121304310
private theorem box12112_3_gram119_checked : box12112_3_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram119_run (by decide +kernel)

private def box12112_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram118_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130))).map Grid.toRows)
private def box12112_3_gram120_run0 : Option (Grid 12) := box12112_3_gram120_run0Rows.map Grid.ofRows
private theorem box12112_3_gram120_run0_eq : (box12112_3_gram118_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130)) = box12112_3_gram120_run0 := by decide +kernel

private theorem box12112_3_gram120_run : box12112_3_gram118_right.bind (run row12112Orientation.signs 7 0xb1a5a1949183b132813251322130) = box12112_3_gram120_run0 :=
  box12112_3_gram120_run0_eq

def box12112_3_gram120 : Tree 12 := .close 7 0xb1a5a1949183b132813251322130
private theorem box12112_3_gram120_checked : box12112_3_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram120_run (by decide +kernel)

def box12112_3_gram118 : Tree 12 := .split 55 0x54baa2859783b263b372b43242514051431054baa8b59365b563b2639582b372b8329271405154bab563b263b372b263b372b263b372b263b37271327285b263b3727532b263b3729183b263b37672859365763275327285b1659582753292719286768372838163508286528632 2 3 (22986655224444) box12112_3_gram119 box12112_3_gram120
private theorem box12112_3_gram118_checked : box12112_3_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram118_run box12112_3_gram118_left_eq box12112_3_gram118_right_eq box12112_3_gram119_checked box12112_3_gram120_checked

private def box12112_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram117_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b37676327532728576838652))).map Grid.toRows)
private def box12112_3_gram121_run0 : Option (Grid 12) := box12112_3_gram121_run0Rows.map Grid.ofRows
private theorem box12112_3_gram121_run0_eq : (box12112_3_gram117_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b37676327532728576838652)) = box12112_3_gram121_run0 := by decide +kernel

private theorem box12112_3_gram121_run : box12112_3_gram117_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b37676327532728576838652) = box12112_3_gram121_run0 :=
  box12112_3_gram121_run0_eq

private def box12112_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram121_run0 0 0 2 3 (22986655224444) false).map Grid.toRows)
private def box12112_3_gram121_left : Option (Grid 12) := box12112_3_gram121_leftRows.map Grid.ofRows
private theorem box12112_3_gram121_left_eq : splitChild? row12112Orientation.signs box12112_3_gram121_run0 0 0 2 3 (22986655224444) false = box12112_3_gram121_left := by decide +kernel

private def box12112_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram121_run0 0 0 2 3 (22986655224444) true).map Grid.toRows)
private def box12112_3_gram121_right : Option (Grid 12) := box12112_3_gram121_rightRows.map Grid.ofRows
private theorem box12112_3_gram121_right_eq : splitChild? row12112Orientation.signs box12112_3_gram121_run0 0 0 2 3 (22986655224444) true = box12112_3_gram121_right := by decide +kernel

private def box12112_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram121_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a1729172b43271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130))).map Grid.toRows)
private def box12112_3_gram122_run0 : Option (Grid 12) := box12112_3_gram122_run0Rows.map Grid.ofRows
private theorem box12112_3_gram122_run0_eq : (box12112_3_gram121_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a1729172b43271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130)) = box12112_3_gram122_run0 := by decide +kernel

private theorem box12112_3_gram122_run : box12112_3_gram121_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a1729172b43271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130) = box12112_3_gram122_run0 :=
  box12112_3_gram122_run0_eq

def box12112_3_gram122 : Tree 12 := .close 22 0xb1a4a194b172a1729172b43271324251421054ba9286a7b5a2857283b563b263b37286327532653251322130
private theorem box12112_3_gram122_checked : box12112_3_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram121_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram122_run (by decide +kernel)

private def box12112_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram121_right.bind (run row12112Orientation.signs 7 0xb1a5a194b5639172b13251322130))).map Grid.toRows)
private def box12112_3_gram123_run0 : Option (Grid 12) := box12112_3_gram123_run0Rows.map Grid.ofRows
private theorem box12112_3_gram123_run0_eq : (box12112_3_gram121_right.bind (run row12112Orientation.signs 7 0xb1a5a194b5639172b13251322130)) = box12112_3_gram123_run0 := by decide +kernel

private theorem box12112_3_gram123_run : box12112_3_gram121_right.bind (run row12112Orientation.signs 7 0xb1a5a194b5639172b13251322130) = box12112_3_gram123_run0 :=
  box12112_3_gram123_run0_eq

def box12112_3_gram123 : Tree 12 := .close 7 0xb1a5a194b5639172b13251322130
private theorem box12112_3_gram123_checked : box12112_3_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram123_run (by decide +kernel)

def box12112_3_gram121 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b3727285b165b263b37676327532728576838652 2 3 (22986655224444) box12112_3_gram122 box12112_3_gram123
private theorem box12112_3_gram121_checked : box12112_3_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram121_run box12112_3_gram121_left_eq box12112_3_gram121_right_eq box12112_3_gram122_checked box12112_3_gram123_checked

def box12112_3_gram117 : Tree 12 := .split 4 0x5163506365326132 2 8 (-169031155205268) box12112_3_gram118 box12112_3_gram121
private theorem box12112_3_gram117_checked : box12112_3_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram117_run box12112_3_gram117_left_eq box12112_3_gram117_right_eq box12112_3_gram118_checked box12112_3_gram121_checked

def box12112_3_gram109 : Tree 12 := .split 12 0x728575327285753251324210728375635162653261322130 3 6 (-25694478668519) box12112_3_gram110 box12112_3_gram117
private theorem box12112_3_gram109_checked : box12112_3_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram109_run box12112_3_gram109_left_eq box12112_3_gram109_right_eq box12112_3_gram110_checked box12112_3_gram117_checked

private def box12112_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram108_right.bind (run row12112Orientation.signs 25 0x8096907160987032907172858052753270325032903175217283918350639362516286326532813261325132603292712130))).map Grid.toRows)
private def box12112_3_gram124_run0 : Option (Grid 12) := box12112_3_gram124_run0Rows.map Grid.ofRows
private theorem box12112_3_gram124_run0_eq : (box12112_3_gram108_right.bind (run row12112Orientation.signs 25 0x8096907160987032907172858052753270325032903175217283918350639362516286326532813261325132603292712130)) = box12112_3_gram124_run0 := by decide +kernel

private theorem box12112_3_gram124_run : box12112_3_gram108_right.bind (run row12112Orientation.signs 25 0x8096907160987032907172858052753270325032903175217283918350639362516286326532813261325132603292712130) = box12112_3_gram124_run0 :=
  box12112_3_gram124_run0_eq

def box12112_3_gram124 : Tree 12 := .close 25 0x8096907160987032907172858052753270325032903175217283918350639362516286326532813261325132603292712130
private theorem box12112_3_gram124_checked : box12112_3_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram124_run (by decide +kernel)

def box12112_3_gram108 : Tree 12 := .split 1 0xa285 2 3 (30756420814440) box12112_3_gram109 box12112_3_gram124
private theorem box12112_3_gram108_checked : box12112_3_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram106_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram108_run box12112_3_gram108_left_eq box12112_3_gram108_right_eq box12112_3_gram109_checked box12112_3_gram124_checked

def box12112_3_gram106 : Tree 12 := .split 5 0x92717683867372638632 2 8 (-180863021787638) box12112_3_gram107 box12112_3_gram108
private theorem box12112_3_gram106_checked : box12112_3_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram106_run box12112_3_gram106_left_eq box12112_3_gram106_right_eq box12112_3_gram107_checked box12112_3_gram108_checked

private def box12112_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram105_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_3_gram125_run0 : Option (Grid 12) := box12112_3_gram125_run0Rows.map Grid.ofRows
private theorem box12112_3_gram125_run0_eq : (box12112_3_gram105_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_3_gram125_run0 := by decide +kernel

private theorem box12112_3_gram125_run : box12112_3_gram105_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_3_gram125_run0 :=
  box12112_3_gram125_run0_eq

private def box12112_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram125_run0 0 0 2 8 (-180863021787638) false).map Grid.toRows)
private def box12112_3_gram125_left : Option (Grid 12) := box12112_3_gram125_leftRows.map Grid.ofRows
private theorem box12112_3_gram125_left_eq : splitChild? row12112Orientation.signs box12112_3_gram125_run0 0 0 2 8 (-180863021787638) false = box12112_3_gram125_left := by decide +kernel

private def box12112_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram125_run0 0 0 2 8 (-180863021787638) true).map Grid.toRows)
private def box12112_3_gram125_right : Option (Grid 12) := box12112_3_gram125_rightRows.map Grid.ofRows
private theorem box12112_3_gram125_right_eq : splitChild? row12112Orientation.signs box12112_3_gram125_run0 0 0 2 8 (-180863021787638) true = box12112_3_gram125_right := by decide +kernel

private def box12112_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram125_left.bind (run row12112Orientation.signs 15 0x528332808062605265323280865353828062605265323280865350828032))).map Grid.toRows)
private def box12112_3_gram126_run0 : Option (Grid 12) := box12112_3_gram126_run0Rows.map Grid.ofRows
private theorem box12112_3_gram126_run0_eq : (box12112_3_gram125_left.bind (run row12112Orientation.signs 15 0x528332808062605265323280865353828062605265323280865350828032)) = box12112_3_gram126_run0 := by decide +kernel

private theorem box12112_3_gram126_run : box12112_3_gram125_left.bind (run row12112Orientation.signs 15 0x528332808062605265323280865353828062605265323280865350828032) = box12112_3_gram126_run0 :=
  box12112_3_gram126_run0_eq

def box12112_3_gram126 : Tree 12 := .close 15 0x528332808062605265323280865353828062605265323280865350828032
private theorem box12112_3_gram126_checked : box12112_3_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram126_run (by decide +kernel)

private def box12112_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram125_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_3_gram127_run0 : Option (Grid 12) := box12112_3_gram127_run0Rows.map Grid.ofRows
private theorem box12112_3_gram127_run0_eq : (box12112_3_gram125_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_3_gram127_run0 := by decide +kernel

private theorem box12112_3_gram127_run : box12112_3_gram125_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_3_gram127_run0 :=
  box12112_3_gram127_run0_eq

private def box12112_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram127_run0 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram127_left : Option (Grid 12) := box12112_3_gram127_leftRows.map Grid.ofRows
private theorem box12112_3_gram127_left_eq : splitChild? row12112Orientation.signs box12112_3_gram127_run0 0 0 2 3 (30756420814440) false = box12112_3_gram127_left := by decide +kernel

private def box12112_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram127_run0 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram127_right : Option (Grid 12) := box12112_3_gram127_rightRows.map Grid.ofRows
private theorem box12112_3_gram127_right_eq : splitChild? row12112Orientation.signs box12112_3_gram127_run0 0 0 2 3 (30756420814440) true = box12112_3_gram127_right := by decide +kernel

private def box12112_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram127_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3727285b165b263753272857532421072857283753251322130))).map Grid.toRows)
private def box12112_3_gram128_run0 : Option (Grid 12) := box12112_3_gram128_run0Rows.map Grid.ofRows
private theorem box12112_3_gram128_run0_eq : (box12112_3_gram127_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3727285b165b263753272857532421072857283753251322130)) = box12112_3_gram128_run0 := by decide +kernel

private theorem box12112_3_gram128_run : box12112_3_gram127_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3727285b165b263753272857532421072857283753251322130) = box12112_3_gram128_run0 :=
  box12112_3_gram128_run0_eq

private def box12112_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram128_run0 0 0 3 6 (-1460664603161) false).map Grid.toRows)
private def box12112_3_gram128_left : Option (Grid 12) := box12112_3_gram128_leftRows.map Grid.ofRows
private theorem box12112_3_gram128_left_eq : splitChild? row12112Orientation.signs box12112_3_gram128_run0 0 0 3 6 (-1460664603161) false = box12112_3_gram128_left := by decide +kernel

private def box12112_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram128_run0 0 0 3 6 (-1460664603161) true).map Grid.toRows)
private def box12112_3_gram128_right : Option (Grid 12) := box12112_3_gram128_rightRows.map Grid.ofRows
private theorem box12112_3_gram128_right_eq : splitChild? row12112Orientation.signs box12112_3_gram128_run0 0 0 3 6 (-1460664603161) true = box12112_3_gram128_right := by decide +kernel

private def box12112_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram128_left.bind (run row12112Orientation.signs 14 0xb263b372425154bab563b263b372b26351635063b372653261326032))).map Grid.toRows)
private def box12112_3_gram129_run0 : Option (Grid 12) := box12112_3_gram129_run0Rows.map Grid.ofRows
private theorem box12112_3_gram129_run0_eq : (box12112_3_gram128_left.bind (run row12112Orientation.signs 14 0xb263b372425154bab563b263b372b26351635063b372653261326032)) = box12112_3_gram129_run0 := by decide +kernel

private theorem box12112_3_gram129_run : box12112_3_gram128_left.bind (run row12112Orientation.signs 14 0xb263b372425154bab563b263b372b26351635063b372653261326032) = box12112_3_gram129_run0 :=
  box12112_3_gram129_run0_eq

private def box12112_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram129_run0 0 0 2 8 (-169031155205268) false).map Grid.toRows)
private def box12112_3_gram129_left : Option (Grid 12) := box12112_3_gram129_leftRows.map Grid.ofRows
private theorem box12112_3_gram129_left_eq : splitChild? row12112Orientation.signs box12112_3_gram129_run0 0 0 2 8 (-169031155205268) false = box12112_3_gram129_left := by decide +kernel

private def box12112_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram129_run0 0 0 2 8 (-169031155205268) true).map Grid.toRows)
private def box12112_3_gram129_right : Option (Grid 12) := box12112_3_gram129_rightRows.map Grid.ofRows
private theorem box12112_3_gram129_right_eq : splitChild? row12112Orientation.signs box12112_3_gram129_run0 0 0 2 8 (-169031155205268) true = box12112_3_gram129_right := by decide +kernel

private def box12112_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram129_left.bind (run row12112Orientation.signs 27 0x6341432143104296436561946453425392714251405154bab563b3729172b43271324310728575634051928676837283508286528632))).map Grid.toRows)
private def box12112_3_gram130_run0 : Option (Grid 12) := box12112_3_gram130_run0Rows.map Grid.ofRows
private theorem box12112_3_gram130_run0_eq : (box12112_3_gram129_left.bind (run row12112Orientation.signs 27 0x6341432143104296436561946453425392714251405154bab563b3729172b43271324310728575634051928676837283508286528632)) = box12112_3_gram130_run0 := by decide +kernel

private theorem box12112_3_gram130_run : box12112_3_gram129_left.bind (run row12112Orientation.signs 27 0x6341432143104296436561946453425392714251405154bab563b3729172b43271324310728575634051928676837283508286528632) = box12112_3_gram130_run0 :=
  box12112_3_gram130_run0_eq

def box12112_3_gram130 : Tree 12 := .close 27 0x6341432143104296436561946453425392714251405154bab563b3729172b43271324310728575634051928676837283508286528632
private theorem box12112_3_gram130_checked : box12112_3_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram130_run (by decide +kernel)

private def box12112_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram129_right.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a3b5a285a1724031a3b7a8b5a7b5a285b56343b2b3727532a8b5b873b263b3727285))).map Grid.toRows)
private def box12112_3_gram131_run0 : Option (Grid 12) := box12112_3_gram131_run0Rows.map Grid.ofRows
private theorem box12112_3_gram131_run0_eq : (box12112_3_gram129_right.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a3b5a285a1724031a3b7a8b5a7b5a285b56343b2b3727532a8b5b873b263b3727285)) = box12112_3_gram131_run0 := by decide +kernel

private theorem box12112_3_gram131_run : box12112_3_gram129_right.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a3b5a285a1724031a3b7a8b5a7b5a285b56343b2b3727532a8b5b873b263b3727285) = box12112_3_gram131_run0 :=
  box12112_3_gram131_run0_eq

def box12112_3_gram131 : Tree 12 := .close 23 0xb1a4b432b132a132a3414310a3b5a285a1724031a3b7a8b5a7b5a285b56343b2b3727532a8b5b873b263b3727285
private theorem box12112_3_gram131_checked : box12112_3_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram131_run (by decide +kernel)

def box12112_3_gram129 : Tree 12 := .split 14 0xb263b372425154bab563b263b372b26351635063b372653261326032 2 8 (-169031155205268) box12112_3_gram130 box12112_3_gram131
private theorem box12112_3_gram129_checked : box12112_3_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram129_run box12112_3_gram129_left_eq box12112_3_gram129_right_eq box12112_3_gram130_checked box12112_3_gram131_checked

private def box12112_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram128_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4636453b432b1324251431054bab43240314310b26343b2b3724251403154bab563b26343b2b372425154bab563b2635163b37265326132))).map Grid.toRows)
private def box12112_3_gram132_run0 : Option (Grid 12) := box12112_3_gram132_run0Rows.map Grid.ofRows
private theorem box12112_3_gram132_run0_eq : (box12112_3_gram128_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4636453b432b1324251431054bab43240314310b26343b2b3724251403154bab563b26343b2b372425154bab563b2635163b37265326132)) = box12112_3_gram132_run0 := by decide +kernel

private theorem box12112_3_gram132_run : box12112_3_gram128_right.bind (run row12112Orientation.signs 30 0xb1a4a154b4636453b432b1324251431054bab43240314310b26343b2b3724251403154bab563b26343b2b372425154bab563b2635163b37265326132) = box12112_3_gram132_run0 :=
  box12112_3_gram132_run0_eq

def box12112_3_gram132 : Tree 12 := .close 30 0xb1a4a154b4636453b432b1324251431054bab43240314310b26343b2b3724251403154bab563b26343b2b372425154bab563b2635163b37265326132
private theorem box12112_3_gram132_checked : box12112_3_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram132_run (by decide +kernel)

def box12112_3_gram128 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b3727285b165b263753272857532421072857283753251322130 3 6 (-1460664603161) box12112_3_gram129 box12112_3_gram132
private theorem box12112_3_gram128_checked : box12112_3_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram127_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram128_run box12112_3_gram128_left_eq box12112_3_gram128_right_eq box12112_3_gram129_checked box12112_3_gram132_checked

private def box12112_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram127_right.bind (run row12112Orientation.signs 30 0x619464818690849064806198908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_3_gram133_run0 : Option (Grid 12) := box12112_3_gram133_run0Rows.map Grid.ofRows
private theorem box12112_3_gram133_run0_eq : (box12112_3_gram127_right.bind (run row12112Orientation.signs 30 0x619464818690849064806198908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130)) = box12112_3_gram133_run0 := by decide +kernel

private theorem box12112_3_gram133_run : box12112_3_gram127_right.bind (run row12112Orientation.signs 30 0x619464818690849064806198908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130) = box12112_3_gram133_run0 :=
  box12112_3_gram133_run0_eq

def box12112_3_gram133 : Tree 12 := .close 30 0x619464818690849064806198908686909071403180527032503284914391728391837183506386539362906281528632813261325132603292712130
private theorem box12112_3_gram133_checked : box12112_3_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram133_run (by decide +kernel)

def box12112_3_gram127 : Tree 12 := .split 1 0x7285 2 3 (30756420814440) box12112_3_gram128 box12112_3_gram133
private theorem box12112_3_gram127_checked : box12112_3_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram127_run box12112_3_gram127_left_eq box12112_3_gram127_right_eq box12112_3_gram128_checked box12112_3_gram133_checked

def box12112_3_gram125 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-180863021787638) box12112_3_gram126 box12112_3_gram127
private theorem box12112_3_gram125_checked : box12112_3_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram125_run box12112_3_gram125_left_eq box12112_3_gram125_right_eq box12112_3_gram126_checked box12112_3_gram127_checked

def box12112_3_gram105 : Tree 12 := .split 3 0x728386322130 3 6 (-13577571635840) box12112_3_gram106 box12112_3_gram125
private theorem box12112_3_gram105_checked : box12112_3_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram105_run box12112_3_gram105_left_eq box12112_3_gram105_right_eq box12112_3_gram106_checked box12112_3_gram125_checked

private def box12112_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram104_right.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_3_gram134_run0 : Option (Grid 12) := box12112_3_gram134_run0Rows.map Grid.ofRows
private theorem box12112_3_gram134_run0_eq : (box12112_3_gram104_right.bind (run row12112Orientation.signs 1 0x5283)) = box12112_3_gram134_run0 := by decide +kernel

private theorem box12112_3_gram134_run : box12112_3_gram104_right.bind (run row12112Orientation.signs 1 0x5283) = box12112_3_gram134_run0 :=
  box12112_3_gram134_run0_eq

def box12112_3_gram134 : Tree 12 := .close 1 0x5283
private theorem box12112_3_gram134_checked : box12112_3_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram134_run (by decide +kernel)

def box12112_3_gram104 : Tree 12 := .split 0 0x0 2 3 (46295951994433) box12112_3_gram105 box12112_3_gram134
theorem box12112_3_gram104_checked : box12112_3_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram104_run box12112_3_gram104_left_eq box12112_3_gram104_right_eq box12112_3_gram105_checked box12112_3_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
