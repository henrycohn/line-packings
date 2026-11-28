module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22604_6_start : Option (Grid 12) := box22604_6_startRows.map Grid.ofRows
private theorem box22604_6_start_eq : (some (angleStart row22604Pattern row22604Cuts (206004498580110, 206373934487043))) = box22604_6_start := by decide +kernel

private def box22604_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_start.bind (run row22604Orientation.signs 13 0x2153715454713210a4962153a8b2718273518531649032802130))).map Grid.toRows)
private def box22604_6_gram0_run0 : Option (Grid 12) := box22604_6_gram0_run0Rows.map Grid.ofRows
private theorem box22604_6_gram0_run0_eq : (box22604_6_start.bind (run row22604Orientation.signs 13 0x2153715454713210a4962153a8b2718273518531649032802130)) = box22604_6_gram0_run0 := by decide +kernel

private theorem box22604_6_gram0_run : box22604_6_start.bind (run row22604Orientation.signs 13 0x2153715454713210a4962153a8b2718273518531649032802130) = box22604_6_gram0_run0 :=
  box22604_6_gram0_run0_eq

private def box22604_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram0_run0 0 0 2 3 (44901604543701) false).map Grid.toRows)
private def box22604_6_gram0_left : Option (Grid 12) := box22604_6_gram0_leftRows.map Grid.ofRows
private theorem box22604_6_gram0_left_eq : splitChild? row22604Orientation.signs box22604_6_gram0_run0 0 0 2 3 (44901604543701) false = box22604_6_gram0_left := by decide +kernel

private def box22604_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram0_run0 0 0 2 3 (44901604543701) true).map Grid.toRows)
private def box22604_6_gram0_right : Option (Grid 12) := box22604_6_gram0_rightRows.map Grid.ofRows
private theorem box22604_6_gram0_right_eq : splitChild? row22604Orientation.signs box22604_6_gram0_run0 0 0 2 3 (44901604543701) true = box22604_6_gram0_right := by decide +kernel

private def box22604_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_6_gram1_run0 : Option (Grid 12) := box22604_6_gram1_run0Rows.map Grid.ofRows
private theorem box22604_6_gram1_run0_eq : (box22604_6_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_6_gram1_run0 := by decide +kernel

private theorem box22604_6_gram1_run : box22604_6_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_6_gram1_run0 :=
  box22604_6_gram1_run0_eq

private def box22604_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram1_run0 0 0 0 9 (43898627962191) false).map Grid.toRows)
private def box22604_6_gram1_left : Option (Grid 12) := box22604_6_gram1_leftRows.map Grid.ofRows
private theorem box22604_6_gram1_left_eq : splitChild? row22604Orientation.signs box22604_6_gram1_run0 0 0 0 9 (43898627962191) false = box22604_6_gram1_left := by decide +kernel

private def box22604_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram1_run0 0 0 0 9 (43898627962191) true).map Grid.toRows)
private def box22604_6_gram1_right : Option (Grid 12) := box22604_6_gram1_rightRows.map Grid.ofRows
private theorem box22604_6_gram1_right_eq : splitChild? row22604Orientation.signs box22604_6_gram1_run0 0 0 0 9 (43898627962191) true = box22604_6_gram1_right := by decide +kernel

private def box22604_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram1_left.bind (run row22604Orientation.signs 4 0x6540849661746490))).map Grid.toRows)
private def box22604_6_gram2_run0 : Option (Grid 12) := box22604_6_gram2_run0Rows.map Grid.ofRows
private theorem box22604_6_gram2_run0_eq : (box22604_6_gram1_left.bind (run row22604Orientation.signs 4 0x6540849661746490)) = box22604_6_gram2_run0 := by decide +kernel

private theorem box22604_6_gram2_run : box22604_6_gram1_left.bind (run row22604Orientation.signs 4 0x6540849661746490) = box22604_6_gram2_run0 :=
  box22604_6_gram2_run0_eq

private def box22604_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram2_run0 0 0 2 3 (32482856314839) false).map Grid.toRows)
private def box22604_6_gram2_left : Option (Grid 12) := box22604_6_gram2_leftRows.map Grid.ofRows
private theorem box22604_6_gram2_left_eq : splitChild? row22604Orientation.signs box22604_6_gram2_run0 0 0 2 3 (32482856314839) false = box22604_6_gram2_left := by decide +kernel

private def box22604_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram2_run0 0 0 2 3 (32482856314839) true).map Grid.toRows)
private def box22604_6_gram2_right : Option (Grid 12) := box22604_6_gram2_rightRows.map Grid.ofRows
private theorem box22604_6_gram2_right_eq : splitChild? row22604Orientation.signs box22604_6_gram2_run0 0 0 2 3 (32482856314839) true = box22604_6_gram2_right := by decide +kernel

private def box22604_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130))).map Grid.toRows)
private def box22604_6_gram3_run0 : Option (Grid 12) := box22604_6_gram3_run0Rows.map Grid.ofRows
private theorem box22604_6_gram3_run0_eq : (box22604_6_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130)) = box22604_6_gram3_run0 := by decide +kernel

private theorem box22604_6_gram3_run : box22604_6_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130) = box22604_6_gram3_run0 :=
  box22604_6_gram3_run0_eq

private def box22604_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram3_run0 0 0 0 9 (31981368024084) false).map Grid.toRows)
private def box22604_6_gram3_left : Option (Grid 12) := box22604_6_gram3_leftRows.map Grid.ofRows
private theorem box22604_6_gram3_left_eq : splitChild? row22604Orientation.signs box22604_6_gram3_run0 0 0 0 9 (31981368024084) false = box22604_6_gram3_left := by decide +kernel

private def box22604_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram3_run0 0 0 0 9 (31981368024084) true).map Grid.toRows)
private def box22604_6_gram3_right : Option (Grid 12) := box22604_6_gram3_rightRows.map Grid.ofRows
private theorem box22604_6_gram3_right_eq : splitChild? row22604Orientation.signs box22604_6_gram3_run0 0 0 0 9 (31981368024084) true = box22604_6_gram3_right := by decide +kernel

private def box22604_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram3_left.bind (run row22604Orientation.signs 32 0x82969586736471649283658285324031649043909860983085a682968096928365824362853280324231403164904390986098308296809692834362803242314031649043909860983082968096928343628032423140316490439098609830829680969283436276428032423140319860426098308296809698308096928343628032649043908296983080324231403161907320951070949764619380939283986343624231649063904390916092309130))).map Grid.toRows)
private def box22604_6_gram4_run0 : Option (Grid 12) := box22604_6_gram4_run0Rows.map Grid.ofRows
private theorem box22604_6_gram4_run0_eq : (box22604_6_gram3_left.bind (run row22604Orientation.signs 32 0x82969586736471649283658285324031649043909860983085a682968096928365824362853280324231403164904390986098308296809692834362803242314031649043909860983082968096928343628032423140316490439098609830829680969283436276428032423140319860426098308296809698308096928343628032649043908296983080324231403161907320951070949764619380939283986343624231649063904390916092309130)) = box22604_6_gram4_run0 := by decide +kernel

private def box22604_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram4_run0.bind (run row22604Orientation.signs 32 0x82969586736471649283658285324031649043909860983085a6829680969283658243628532803242314031649043909860983082968096928343628032423140316490439098609830829680969283436280324231403164904390986098308296809692834362764280324231403198604260))).map Grid.toRows)
private def box22604_6_gram4_run32 : Option (Grid 12) := box22604_6_gram4_run32Rows.map Grid.ofRows
private theorem box22604_6_gram4_run32_eq : (box22604_6_gram4_run0.bind (run row22604Orientation.signs 32 0x82969586736471649283658285324031649043909860983085a6829680969283658243628532803242314031649043909860983082968096928343628032423140316490439098609830829680969283436280324231403164904390986098308296809692834362764280324231403198604260)) = box22604_6_gram4_run32 := by decide +kernel

private def box22604_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram4_run32.bind (run row22604Orientation.signs 26 0x82969586736471649283658285324031649043909860983085a68296809692836582436285328032423140316490439098609830))).map Grid.toRows)
private def box22604_6_gram4_run64 : Option (Grid 12) := box22604_6_gram4_run64Rows.map Grid.ofRows
private theorem box22604_6_gram4_run64_eq : (box22604_6_gram4_run32.bind (run row22604Orientation.signs 26 0x82969586736471649283658285324031649043909860983085a68296809692836582436285328032423140316490439098609830)) = box22604_6_gram4_run64 := by decide +kernel

private theorem box22604_6_gram4_run : box22604_6_gram3_left.bind (run row22604Orientation.signs 90 0x82969586736471649283658285324031649043909860983085a682968096928365824362853280324231403164904390986098308296809692834362803242314031649043909860983082968096928343628032423140316490439098609830829680969283436276428032423140319860426098308296809698308096928343628032649043908296983080324231403161907320951070949764619380939283986343624231649063904390916092309130) = box22604_6_gram4_run64 :=
  run_from_eq row22604Orientation.signs 32 58 0x82969586736471649283658285324031649043909860983085a682968096928365824362853280324231403164904390986098308296809692834362803242314031649043909860983082968096928343628032423140316490439098609830829680969283436276428032423140319860426098308296809698308096928343628032649043908296983080324231403161907320951070949764619380939283986343624231649063904390916092309130 box22604_6_gram4_run0_eq (run_from_eq row22604Orientation.signs 32 26 0x82969586736471649283658285324031649043909860983085a6829680969283658243628532803242314031649043909860983082968096928343628032423140316490439098609830829680969283436280324231403164904390986098308296809692834362764280324231403198604260 box22604_6_gram4_run32_eq (box22604_6_gram4_run64_eq))

private def box22604_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram4_run64 0 0 2 3 (26273482200408) false).map Grid.toRows)
private def box22604_6_gram4_left : Option (Grid 12) := box22604_6_gram4_leftRows.map Grid.ofRows
private theorem box22604_6_gram4_left_eq : splitChild? row22604Orientation.signs box22604_6_gram4_run64 0 0 2 3 (26273482200408) false = box22604_6_gram4_left := by decide +kernel

private def box22604_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram4_run64 0 0 2 3 (26273482200408) true).map Grid.toRows)
private def box22604_6_gram4_right : Option (Grid 12) := box22604_6_gram4_rightRows.map Grid.ofRows
private theorem box22604_6_gram4_right_eq : splitChild? row22604Orientation.signs box22604_6_gram4_run64 0 0 2 3 (26273482200408) true = box22604_6_gram4_right := by decide +kernel

private def box22604_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram4_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b48042608296958673649283b2736582b382b082803284614031732198309510b28782967164928398634362635261527642873285328432813280324231872173215021426092302130))).map Grid.toRows)
private def box22604_6_gram5_run0 : Option (Grid 12) := box22604_6_gram5_run0Rows.map Grid.ofRows
private theorem box22604_6_gram5_run0_eq : (box22604_6_gram4_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b48042608296958673649283b2736582b382b082803284614031732198309510b28782967164928398634362635261527642873285328432813280324231872173215021426092302130)) = box22604_6_gram5_run0 := by decide +kernel

private def box22604_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram5_run0.bind (run row22604Orientation.signs 21 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b4804260829695867364))).map Grid.toRows)
private def box22604_6_gram5_run32 : Option (Grid 12) := box22604_6_gram5_run32Rows.map Grid.ofRows
private theorem box22604_6_gram5_run32_eq : (box22604_6_gram5_run0.bind (run row22604Orientation.signs 21 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b4804260829695867364)) = box22604_6_gram5_run32 := by decide +kernel

private theorem box22604_6_gram5_run : box22604_6_gram4_left.bind (run row22604Orientation.signs 53 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b48042608296958673649283b2736582b382b082803284614031732198309510b28782967164928398634362635261527642873285328432813280324231872173215021426092302130) = box22604_6_gram5_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b48042608296958673649283b2736582b382b082803284614031732198309510b28782967164928398634362635261527642873285328432813280324231872173215021426092302130 box22604_6_gram5_run0_eq (box22604_6_gram5_run32_eq)

def box22604_6_gram5 : Tree 12 := .close 53 0x85baa8b9b5a9b9a5b9749764b983b573b482b382b53285327532843242314390b48042608296958673649283b2736582b382b082803284614031732198309510b28782967164928398634362635261527642873285328432813280324231872173215021426092302130
private theorem box22604_6_gram5_checked : box22604_6_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box22604_6_gram5_run (by decide +kernel)

private def box22604_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram4_right.bind (run row22604Orientation.signs 25 0x86a5a895a9856584856484939863984395434362635263428532843264324351325154314231532164905490439042602130))).map Grid.toRows)
private def box22604_6_gram6_run0 : Option (Grid 12) := box22604_6_gram6_run0Rows.map Grid.ofRows
private theorem box22604_6_gram6_run0_eq : (box22604_6_gram4_right.bind (run row22604Orientation.signs 25 0x86a5a895a9856584856484939863984395434362635263428532843264324351325154314231532164905490439042602130)) = box22604_6_gram6_run0 := by decide +kernel

private theorem box22604_6_gram6_run : box22604_6_gram4_right.bind (run row22604Orientation.signs 25 0x86a5a895a9856584856484939863984395434362635263428532843264324351325154314231532164905490439042602130) = box22604_6_gram6_run0 :=
  box22604_6_gram6_run0_eq

def box22604_6_gram6 : Tree 12 := .close 25 0x86a5a895a9856584856484939863984395434362635263428532843264324351325154314231532164905490439042602130
private theorem box22604_6_gram6_checked : box22604_6_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram6_run (by decide +kernel)

def box22604_6_gram4 : Tree 12 := .split 90 0x82969586736471649283658285324031649043909860983085a682968096928365824362853280324231403164904390986098308296809692834362803242314031649043909860983082968096928343628032423140316490439098609830829680969283436276428032423140319860426098308296809698308096928343628032649043908296983080324231403161907320951070949764619380939283986343624231649063904390916092309130 2 3 (26273482200408) box22604_6_gram5 box22604_6_gram6
private theorem box22604_6_gram4_checked : box22604_6_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram4_run box22604_6_gram4_left_eq box22604_6_gram4_right_eq box22604_6_gram5_checked box22604_6_gram6_checked

private def box22604_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram3_right.bind (run row22604Orientation.signs 29 0x40315021649043907194215395628132547197415341923140317194619343915471913073207094976471647642423164906390439091609140))).map Grid.toRows)
private def box22604_6_gram7_run0 : Option (Grid 12) := box22604_6_gram7_run0Rows.map Grid.ofRows
private theorem box22604_6_gram7_run0_eq : (box22604_6_gram3_right.bind (run row22604Orientation.signs 29 0x40315021649043907194215395628132547197415341923140317194619343915471913073207094976471647642423164906390439091609140)) = box22604_6_gram7_run0 := by decide +kernel

private theorem box22604_6_gram7_run : box22604_6_gram3_right.bind (run row22604Orientation.signs 29 0x40315021649043907194215395628132547197415341923140317194619343915471913073207094976471647642423164906390439091609140) = box22604_6_gram7_run0 :=
  box22604_6_gram7_run0_eq

private def box22604_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram7_run0 0 0 2 3 (26273482200408) false).map Grid.toRows)
private def box22604_6_gram7_left : Option (Grid 12) := box22604_6_gram7_leftRows.map Grid.ofRows
private theorem box22604_6_gram7_left_eq : splitChild? row22604Orientation.signs box22604_6_gram7_run0 0 0 2 3 (26273482200408) false = box22604_6_gram7_left := by decide +kernel

private def box22604_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram7_run0 0 0 2 3 (26273482200408) true).map Grid.toRows)
private def box22604_6_gram7_right : Option (Grid 12) := box22604_6_gram7_rightRows.map Grid.ofRows
private theorem box22604_6_gram7_right_eq : splitChild? row22604Orientation.signs box22604_6_gram7_run0 0 0 2 3 (26273482200408) true = box22604_6_gram7_right := by decide +kernel

private def box22604_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram7_left.bind (run row22604Orientation.signs 11 0xb2878721719497646352753281328032732165402130))).map Grid.toRows)
private def box22604_6_gram8_run0 : Option (Grid 12) := box22604_6_gram8_run0Rows.map Grid.ofRows
private theorem box22604_6_gram8_run0_eq : (box22604_6_gram7_left.bind (run row22604Orientation.signs 11 0xb2878721719497646352753281328032732165402130)) = box22604_6_gram8_run0 := by decide +kernel

private theorem box22604_6_gram8_run : box22604_6_gram7_left.bind (run row22604Orientation.signs 11 0xb2878721719497646352753281328032732165402130) = box22604_6_gram8_run0 :=
  box22604_6_gram8_run0_eq

private def box22604_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram8_run0 0 0 0 9 (37939997993137) false).map Grid.toRows)
private def box22604_6_gram8_left : Option (Grid 12) := box22604_6_gram8_leftRows.map Grid.ofRows
private theorem box22604_6_gram8_left_eq : splitChild? row22604Orientation.signs box22604_6_gram8_run0 0 0 0 9 (37939997993137) false = box22604_6_gram8_left := by decide +kernel

private def box22604_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram8_run0 0 0 0 9 (37939997993137) true).map Grid.toRows)
private def box22604_6_gram8_right : Option (Grid 12) := box22604_6_gram8_rightRows.map Grid.ofRows
private theorem box22604_6_gram8_right_eq : splitChild? row22604Orientation.signs box22604_6_gram8_run0 0 0 0 9 (37939997993137) true = box22604_6_gram8_right := by decide +kernel

private def box22604_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram8_left.bind (run row22604Orientation.signs 32 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431423187217621732143907194976473648193b273b382547197414031732164904390829671949764736461939863956297414031649063904390983092309130))).map Grid.toRows)
private def box22604_6_gram9_run0 : Option (Grid 12) := box22604_6_gram9_run0Rows.map Grid.ofRows
private theorem box22604_6_gram9_run0_eq : (box22604_6_gram8_left.bind (run row22604Orientation.signs 32 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431423187217621732143907194976473648193b273b382547197414031732164904390829671949764736461939863956297414031649063904390983092309130)) = box22604_6_gram9_run0 := by decide +kernel

private def box22604_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram9_run0.bind (run row22604Orientation.signs 19 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431))).map Grid.toRows)
private def box22604_6_gram9_run32 : Option (Grid 12) := box22604_6_gram9_run32Rows.map Grid.ofRows
private theorem box22604_6_gram9_run32_eq : (box22604_6_gram9_run0.bind (run row22604Orientation.signs 19 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431)) = box22604_6_gram9_run32 := by decide +kernel

private theorem box22604_6_gram9_run : box22604_6_gram8_left.bind (run row22604Orientation.signs 51 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431423187217621732143907194976473648193b273b382547197414031732164904390829671949764736461939863956297414031649063904390983092309130) = box22604_6_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 19 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431423187217621732143907194976473648193b273b382547197414031732164904390829671949764736461939863956297414031649063904390983092309130 box22604_6_gram9_run0_eq (box22604_6_gram9_run32_eq)

def box22604_6_gram9 : Tree 12 := .close 51 0x85bab5a9a876a795b974b983b573b482b382b53285327532b432843284619741954153415431423187217621732143907194976473648193b273b382547197414031732164904390829671949764736461939863956297414031649063904390983092309130
private theorem box22604_6_gram9_checked : box22604_6_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box22604_6_gram9_run (by decide +kernel)

private def box22604_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram8_right.bind (run row22604Orientation.signs 32 0xb287b475a175974154314390a7957194b38287619741954154314031762143907194547197414031439071949764974140316490439061934031639043909130))).map Grid.toRows)
private def box22604_6_gram10_run0 : Option (Grid 12) := box22604_6_gram10_run0Rows.map Grid.ofRows
private theorem box22604_6_gram10_run0_eq : (box22604_6_gram8_right.bind (run row22604Orientation.signs 32 0xb287b475a175974154314390a7957194b38287619741954154314031762143907194547197414031439071949764974140316490439061934031639043909130)) = box22604_6_gram10_run0 := by decide +kernel

private theorem box22604_6_gram10_run : box22604_6_gram8_right.bind (run row22604Orientation.signs 32 0xb287b475a175974154314390a7957194b38287619741954154314031762143907194547197414031439071949764974140316490439061934031639043909130) = box22604_6_gram10_run0 :=
  box22604_6_gram10_run0_eq

private def box22604_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram10_run0 0 0 2 3 (23168795143193) false).map Grid.toRows)
private def box22604_6_gram10_left : Option (Grid 12) := box22604_6_gram10_leftRows.map Grid.ofRows
private theorem box22604_6_gram10_left_eq : splitChild? row22604Orientation.signs box22604_6_gram10_run0 0 0 2 3 (23168795143193) false = box22604_6_gram10_left := by decide +kernel

private def box22604_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram10_run0 0 0 2 3 (23168795143193) true).map Grid.toRows)
private def box22604_6_gram10_right : Option (Grid 12) := box22604_6_gram10_rightRows.map Grid.ofRows
private theorem box22604_6_gram10_right_eq : splitChild? row22604Orientation.signs box22604_6_gram10_run0 0 0 2 3 (23168795143193) true = box22604_6_gram10_right := by decide +kernel

private def box22604_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram10_left.bind (run row22604Orientation.signs 12 0x8532825185a6a8906540a0959562a0519231502192302130))).map Grid.toRows)
private def box22604_6_gram11_run0 : Option (Grid 12) := box22604_6_gram11_run0Rows.map Grid.ofRows
private theorem box22604_6_gram11_run0_eq : (box22604_6_gram10_left.bind (run row22604Orientation.signs 12 0x8532825185a6a8906540a0959562a0519231502192302130)) = box22604_6_gram11_run0 := by decide +kernel

private theorem box22604_6_gram11_run : box22604_6_gram10_left.bind (run row22604Orientation.signs 12 0x8532825185a6a8906540a0959562a0519231502192302130) = box22604_6_gram11_run0 :=
  box22604_6_gram11_run0_eq

def box22604_6_gram11 : Tree 12 := .close 12 0x8532825185a6a8906540a0959562a0519231502192302130
private theorem box22604_6_gram11_checked : box22604_6_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box22604_6_gram11_run (by decide +kernel)

private def box22604_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram10_right.bind (run row22604Orientation.signs 26 0x8352853285bab5a98296a876a795b974b983b5739863b3829562635298328732b532753282619531923176217321532192302130))).map Grid.toRows)
private def box22604_6_gram12_run0 : Option (Grid 12) := box22604_6_gram12_run0Rows.map Grid.ofRows
private theorem box22604_6_gram12_run0_eq : (box22604_6_gram10_right.bind (run row22604Orientation.signs 26 0x8352853285bab5a98296a876a795b974b983b5739863b3829562635298328732b532753282619531923176217321532192302130)) = box22604_6_gram12_run0 := by decide +kernel

private theorem box22604_6_gram12_run : box22604_6_gram10_right.bind (run row22604Orientation.signs 26 0x8352853285bab5a98296a876a795b974b983b5739863b3829562635298328732b532753282619531923176217321532192302130) = box22604_6_gram12_run0 :=
  box22604_6_gram12_run0_eq

def box22604_6_gram12 : Tree 12 := .close 26 0x8352853285bab5a98296a876a795b974b983b5739863b3829562635298328732b532753282619531923176217321532192302130
private theorem box22604_6_gram12_checked : box22604_6_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram12_run (by decide +kernel)

def box22604_6_gram10 : Tree 12 := .split 32 0xb287b475a175974154314390a7957194b38287619741954154314031762143907194547197414031439071949764974140316490439061934031639043909130 2 3 (23168795143193) box22604_6_gram11 box22604_6_gram12
private theorem box22604_6_gram10_checked : box22604_6_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box22604_6_gram10_run box22604_6_gram10_left_eq box22604_6_gram10_right_eq box22604_6_gram11_checked box22604_6_gram12_checked

def box22604_6_gram8 : Tree 12 := .split 11 0xb2878721719497646352753281328032732165402130 0 9 (37939997993137) box22604_6_gram9 box22604_6_gram10
private theorem box22604_6_gram8_checked : box22604_6_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram8_run box22604_6_gram8_left_eq box22604_6_gram8_right_eq box22604_6_gram9_checked box22604_6_gram10_checked

private def box22604_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram7_right.bind (run row22604Orientation.signs 32 0x98a5a895a985956285323251953192315321a9809860213085a68296a876a795a0956593986397532153956263529832753280323251953192318721762173215321502165402130))).map Grid.toRows)
private def box22604_6_gram13_run0 : Option (Grid 12) := box22604_6_gram13_run0Rows.map Grid.ofRows
private theorem box22604_6_gram13_run0_eq : (box22604_6_gram7_right.bind (run row22604Orientation.signs 32 0x98a5a895a985956285323251953192315321a9809860213085a68296a876a795a0956593986397532153956263529832753280323251953192318721762173215321502165402130)) = box22604_6_gram13_run0 := by decide +kernel

private def box22604_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram13_run0.bind (run row22604Orientation.signs 4 0x98a5a895a9859562))).map Grid.toRows)
private def box22604_6_gram13_run32 : Option (Grid 12) := box22604_6_gram13_run32Rows.map Grid.ofRows
private theorem box22604_6_gram13_run32_eq : (box22604_6_gram13_run0.bind (run row22604Orientation.signs 4 0x98a5a895a9859562)) = box22604_6_gram13_run32 := by decide +kernel

private theorem box22604_6_gram13_run : box22604_6_gram7_right.bind (run row22604Orientation.signs 36 0x98a5a895a985956285323251953192315321a9809860213085a68296a876a795a0956593986397532153956263529832753280323251953192318721762173215321502165402130) = box22604_6_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0x98a5a895a985956285323251953192315321a9809860213085a68296a876a795a0956593986397532153956263529832753280323251953192318721762173215321502165402130 box22604_6_gram13_run0_eq (box22604_6_gram13_run32_eq)

def box22604_6_gram13 : Tree 12 := .close 36 0x98a5a895a985956285323251953192315321a9809860213085a68296a876a795a0956593986397532153956263529832753280323251953192318721762173215321502165402130
private theorem box22604_6_gram13_checked : box22604_6_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram13_run (by decide +kernel)

def box22604_6_gram7 : Tree 12 := .split 29 0x40315021649043907194215395628132547197415341923140317194619343915471913073207094976471647642423164906390439091609140 2 3 (26273482200408) box22604_6_gram8 box22604_6_gram13
private theorem box22604_6_gram7_checked : box22604_6_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_6_gram7_run box22604_6_gram7_left_eq box22604_6_gram7_right_eq box22604_6_gram8_checked box22604_6_gram13_checked

def box22604_6_gram3 : Tree 12 := .split 4 0x6152215363522130 0 9 (31981368024084) box22604_6_gram4 box22604_6_gram7
private theorem box22604_6_gram3_checked : box22604_6_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram3_run box22604_6_gram3_left_eq box22604_6_gram3_right_eq box22604_6_gram4_checked box22604_6_gram7_checked

private def box22604_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_6_gram14_run0 : Option (Grid 12) := box22604_6_gram14_run0Rows.map Grid.ofRows
private theorem box22604_6_gram14_run0_eq : (box22604_6_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_6_gram14_run0 := by decide +kernel

private theorem box22604_6_gram14_run : box22604_6_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_6_gram14_run0 :=
  box22604_6_gram14_run0_eq

def box22604_6_gram14 : Tree 12 := .close 2 0x50212130
private theorem box22604_6_gram14_checked : box22604_6_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram14_run (by decide +kernel)

def box22604_6_gram2 : Tree 12 := .split 4 0x6540849661746490 2 3 (32482856314839) box22604_6_gram3 box22604_6_gram14
private theorem box22604_6_gram2_checked : box22604_6_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram2_run box22604_6_gram2_left_eq box22604_6_gram2_right_eq box22604_6_gram3_checked box22604_6_gram14_checked

private def box22604_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130a09697649140))).map Grid.toRows)
private def box22604_6_gram15_run0 : Option (Grid 12) := box22604_6_gram15_run0Rows.map Grid.ofRows
private theorem box22604_6_gram15_run0_eq : (box22604_6_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130a09697649140)) = box22604_6_gram15_run0 := by decide +kernel

private theorem box22604_6_gram15_run : box22604_6_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130a09697649140) = box22604_6_gram15_run0 :=
  box22604_6_gram15_run0_eq

private def box22604_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram15_run0 0 0 2 3 (32482856314839) false).map Grid.toRows)
private def box22604_6_gram15_left : Option (Grid 12) := box22604_6_gram15_leftRows.map Grid.ofRows
private theorem box22604_6_gram15_left_eq : splitChild? row22604Orientation.signs box22604_6_gram15_run0 0 0 2 3 (32482856314839) false = box22604_6_gram15_left := by decide +kernel

private def box22604_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram15_run0 0 0 2 3 (32482856314839) true).map Grid.toRows)
private def box22604_6_gram15_right : Option (Grid 12) := box22604_6_gram15_rightRows.map Grid.ofRows
private theorem box22604_6_gram15_right_eq : splitChild? row22604Orientation.signs box22604_6_gram15_run0 0 0 2 3 (32482856314839) true = box22604_6_gram15_right := by decide +kernel

private def box22604_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram15_left.bind (run row22604Orientation.signs 6 0x4351a2757532803254717341))).map Grid.toRows)
private def box22604_6_gram16_run0 : Option (Grid 12) := box22604_6_gram16_run0Rows.map Grid.ofRows
private theorem box22604_6_gram16_run0_eq : (box22604_6_gram15_left.bind (run row22604Orientation.signs 6 0x4351a2757532803254717341)) = box22604_6_gram16_run0 := by decide +kernel

private theorem box22604_6_gram16_run : box22604_6_gram15_left.bind (run row22604Orientation.signs 6 0x4351a2757532803254717341) = box22604_6_gram16_run0 :=
  box22604_6_gram16_run0_eq

private def box22604_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram16_run0 0 0 0 9 (55815887900297) false).map Grid.toRows)
private def box22604_6_gram16_left : Option (Grid 12) := box22604_6_gram16_leftRows.map Grid.ofRows
private theorem box22604_6_gram16_left_eq : splitChild? row22604Orientation.signs box22604_6_gram16_run0 0 0 0 9 (55815887900297) false = box22604_6_gram16_left := by decide +kernel

private def box22604_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram16_run0 0 0 0 9 (55815887900297) true).map Grid.toRows)
private def box22604_6_gram16_right : Option (Grid 12) := box22604_6_gram16_rightRows.map Grid.ofRows
private theorem box22604_6_gram16_right_eq : splitChild? row22604Orientation.signs box22604_6_gram16_run0 0 0 0 9 (55815887900297) true = box22604_6_gram16_right := by decide +kernel

private def box22604_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram16_left.bind (run row22604Orientation.signs 24 0x215340314390719497414031439071949741954153414031439071945471974140314390719497644031649043909130))).map Grid.toRows)
private def box22604_6_gram17_run0 : Option (Grid 12) := box22604_6_gram17_run0Rows.map Grid.ofRows
private theorem box22604_6_gram17_run0_eq : (box22604_6_gram16_left.bind (run row22604Orientation.signs 24 0x215340314390719497414031439071949741954153414031439071945471974140314390719497644031649043909130)) = box22604_6_gram17_run0 := by decide +kernel

private theorem box22604_6_gram17_run : box22604_6_gram16_left.bind (run row22604Orientation.signs 24 0x215340314390719497414031439071949741954153414031439071945471974140314390719497644031649043909130) = box22604_6_gram17_run0 :=
  box22604_6_gram17_run0_eq

private def box22604_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram17_run0 0 0 2 3 (26273482200408) false).map Grid.toRows)
private def box22604_6_gram17_left : Option (Grid 12) := box22604_6_gram17_leftRows.map Grid.ofRows
private theorem box22604_6_gram17_left_eq : splitChild? row22604Orientation.signs box22604_6_gram17_run0 0 0 2 3 (26273482200408) false = box22604_6_gram17_left := by decide +kernel

private def box22604_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram17_run0 0 0 2 3 (26273482200408) true).map Grid.toRows)
private def box22604_6_gram17_right : Option (Grid 12) := box22604_6_gram17_rightRows.map Grid.ofRows
private theorem box22604_6_gram17_right_eq : splitChild? row22604Orientation.signs box22604_6_gram17_run0 0 0 2 3 (26273482200408) true = box22604_6_gram17_right := by decide +kernel

private def box22604_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram17_left.bind (run row22604Orientation.signs 16 0xa8b2a05240314390a296a2756352853275324031732150214390654092302130))).map Grid.toRows)
private def box22604_6_gram18_run0 : Option (Grid 12) := box22604_6_gram18_run0Rows.map Grid.ofRows
private theorem box22604_6_gram18_run0_eq : (box22604_6_gram17_left.bind (run row22604Orientation.signs 16 0xa8b2a05240314390a296a2756352853275324031732150214390654092302130)) = box22604_6_gram18_run0 := by decide +kernel

private theorem box22604_6_gram18_run : box22604_6_gram17_left.bind (run row22604Orientation.signs 16 0xa8b2a05240314390a296a2756352853275324031732150214390654092302130) = box22604_6_gram18_run0 :=
  box22604_6_gram18_run0_eq

private def box22604_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram18_run0 0 0 0 9 (49857257931244) false).map Grid.toRows)
private def box22604_6_gram18_left : Option (Grid 12) := box22604_6_gram18_leftRows.map Grid.ofRows
private theorem box22604_6_gram18_left_eq : splitChild? row22604Orientation.signs box22604_6_gram18_run0 0 0 0 9 (49857257931244) false = box22604_6_gram18_left := by decide +kernel

private def box22604_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_6_gram18_run0 0 0 0 9 (49857257931244) true).map Grid.toRows)
private def box22604_6_gram18_right : Option (Grid 12) := box22604_6_gram18_rightRows.map Grid.ofRows
private theorem box22604_6_gram18_right_eq : splitChild? row22604Orientation.signs box22604_6_gram18_run0 0 0 0 9 (49857257931244) true = box22604_6_gram18_right := by decide +kernel

private def box22604_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram18_left.bind (run row22604Orientation.signs 30 0x835285a6829698a595415431a8904390654085a6a095a0525471403143906540a2967194976498639741954154319231403164906390439092309130))).map Grid.toRows)
private def box22604_6_gram19_run0 : Option (Grid 12) := box22604_6_gram19_run0Rows.map Grid.ofRows
private theorem box22604_6_gram19_run0_eq : (box22604_6_gram18_left.bind (run row22604Orientation.signs 30 0x835285a6829698a595415431a8904390654085a6a095a0525471403143906540a2967194976498639741954154319231403164906390439092309130)) = box22604_6_gram19_run0 := by decide +kernel

private theorem box22604_6_gram19_run : box22604_6_gram18_left.bind (run row22604Orientation.signs 30 0x835285a6829698a595415431a8904390654085a6a095a0525471403143906540a2967194976498639741954154319231403164906390439092309130) = box22604_6_gram19_run0 :=
  box22604_6_gram19_run0_eq

def box22604_6_gram19 : Tree 12 := .close 30 0x835285a6829698a595415431a8904390654085a6a095a0525471403143906540a2967194976498639741954154319231403164906390439092309130
private theorem box22604_6_gram19_checked : box22604_6_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box22604_6_gram19_run (by decide +kernel)

private def box22604_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram18_right.bind (run row22604Orientation.signs 10 0x8253538285a6a8906540a0959541543143909130))).map Grid.toRows)
private def box22604_6_gram20_run0 : Option (Grid 12) := box22604_6_gram20_run0Rows.map Grid.ofRows
private theorem box22604_6_gram20_run0_eq : (box22604_6_gram18_right.bind (run row22604Orientation.signs 10 0x8253538285a6a8906540a0959541543143909130)) = box22604_6_gram20_run0 := by decide +kernel

private theorem box22604_6_gram20_run : box22604_6_gram18_right.bind (run row22604Orientation.signs 10 0x8253538285a6a8906540a0959541543143909130) = box22604_6_gram20_run0 :=
  box22604_6_gram20_run0_eq

def box22604_6_gram20 : Tree 12 := .close 10 0x8253538285a6a8906540a0959541543143909130
private theorem box22604_6_gram20_checked : box22604_6_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram20_run (by decide +kernel)

def box22604_6_gram18 : Tree 12 := .split 16 0xa8b2a05240314390a296a2756352853275324031732150214390654092302130 0 9 (49857257931244) box22604_6_gram19 box22604_6_gram20
private theorem box22604_6_gram18_checked : box22604_6_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram18_run box22604_6_gram18_left_eq box22604_6_gram18_right_eq box22604_6_gram19_checked box22604_6_gram20_checked

private def box22604_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram17_right.bind (run row22604Orientation.signs 27 0xa283a253a3823251a890a390a290a9809860a34092302130a095a362635298328032325195319231403153215021a490439065402130))).map Grid.toRows)
private def box22604_6_gram21_run0 : Option (Grid 12) := box22604_6_gram21_run0Rows.map Grid.ofRows
private theorem box22604_6_gram21_run0_eq : (box22604_6_gram17_right.bind (run row22604Orientation.signs 27 0xa283a253a3823251a890a390a290a9809860a34092302130a095a362635298328032325195319231403153215021a490439065402130)) = box22604_6_gram21_run0 := by decide +kernel

private theorem box22604_6_gram21_run : box22604_6_gram17_right.bind (run row22604Orientation.signs 27 0xa283a253a3823251a890a390a290a9809860a34092302130a095a362635298328032325195319231403153215021a490439065402130) = box22604_6_gram21_run0 :=
  box22604_6_gram21_run0_eq

def box22604_6_gram21 : Tree 12 := .close 27 0xa283a253a3823251a890a390a290a9809860a34092302130a095a362635298328032325195319231403153215021a490439065402130
private theorem box22604_6_gram21_checked : box22604_6_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram21_run (by decide +kernel)

def box22604_6_gram17 : Tree 12 := .split 24 0x215340314390719497414031439071949741954153414031439071945471974140314390719497644031649043909130 2 3 (26273482200408) box22604_6_gram18 box22604_6_gram21
private theorem box22604_6_gram17_checked : box22604_6_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram17_run box22604_6_gram17_left_eq box22604_6_gram17_right_eq box22604_6_gram18_checked box22604_6_gram21_checked

private def box22604_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram16_right.bind (run row22604Orientation.signs 32 0xa283a253a386a395a890a360a0956352a0529541543150314390a2755341403143906540a7955471435197419541543140314390719497535471974195417341534154314031a2967194975343919741954153415431439092309130))).map Grid.toRows)
private def box22604_6_gram22_run0 : Option (Grid 12) := box22604_6_gram22_run0Rows.map Grid.ofRows
private theorem box22604_6_gram22_run0_eq : (box22604_6_gram16_right.bind (run row22604Orientation.signs 32 0xa283a253a386a395a890a360a0956352a0529541543150314390a2755341403143906540a7955471435197419541543140314390719497535471974195417341534154314031a2967194975343919741954153415431439092309130)) = box22604_6_gram22_run0 := by decide +kernel

private def box22604_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram22_run0.bind (run row22604Orientation.signs 14 0xa283a253a386a395a890a360a0956352a0529541543150314390a275))).map Grid.toRows)
private def box22604_6_gram22_run32 : Option (Grid 12) := box22604_6_gram22_run32Rows.map Grid.ofRows
private theorem box22604_6_gram22_run32_eq : (box22604_6_gram22_run0.bind (run row22604Orientation.signs 14 0xa283a253a386a395a890a360a0956352a0529541543150314390a275)) = box22604_6_gram22_run32 := by decide +kernel

private theorem box22604_6_gram22_run : box22604_6_gram16_right.bind (run row22604Orientation.signs 46 0xa283a253a386a395a890a360a0956352a0529541543150314390a2755341403143906540a7955471435197419541543140314390719497535471974195417341534154314031a2967194975343919741954153415431439092309130) = box22604_6_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 14 0xa283a253a386a395a890a360a0956352a0529541543150314390a2755341403143906540a7955471435197419541543140314390719497535471974195417341534154314031a2967194975343919741954153415431439092309130 box22604_6_gram22_run0_eq (box22604_6_gram22_run32_eq)

def box22604_6_gram22 : Tree 12 := .close 46 0xa283a253a386a395a890a360a0956352a0529541543150314390a2755341403143906540a7955471435197419541543140314390719497535471974195417341534154314031a2967194975343919741954153415431439092309130
private theorem box22604_6_gram22_checked : box22604_6_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram22_run (by decide +kernel)

def box22604_6_gram16 : Tree 12 := .split 6 0x4351a2757532803254717341 0 9 (55815887900297) box22604_6_gram17 box22604_6_gram22
private theorem box22604_6_gram16_checked : box22604_6_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram16_run box22604_6_gram16_left_eq box22604_6_gram16_right_eq box22604_6_gram17_checked box22604_6_gram22_checked

private def box22604_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram15_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_6_gram23_run0 : Option (Grid 12) := box22604_6_gram23_run0Rows.map Grid.ofRows
private theorem box22604_6_gram23_run0_eq : (box22604_6_gram15_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_6_gram23_run0 := by decide +kernel

private theorem box22604_6_gram23_run : box22604_6_gram15_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_6_gram23_run0 :=
  box22604_6_gram23_run0_eq

def box22604_6_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_6_gram23_checked : box22604_6_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram23_run (by decide +kernel)

def box22604_6_gram15 : Tree 12 := .split 6 0x719443919130a09697649140 2 3 (32482856314839) box22604_6_gram16 box22604_6_gram23
private theorem box22604_6_gram15_checked : box22604_6_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_6_gram15_run box22604_6_gram15_left_eq box22604_6_gram15_right_eq box22604_6_gram16_checked box22604_6_gram23_checked

def box22604_6_gram1 : Tree 12 := .split 2 0x50212130 0 9 (43898627962191) box22604_6_gram2 box22604_6_gram15
private theorem box22604_6_gram1_checked : box22604_6_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_6_gram1_run box22604_6_gram1_left_eq box22604_6_gram1_right_eq box22604_6_gram2_checked box22604_6_gram15_checked

private def box22604_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_6_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_6_gram24_run0 : Option (Grid 12) := box22604_6_gram24_run0Rows.map Grid.ofRows
private theorem box22604_6_gram24_run0_eq : (box22604_6_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_6_gram24_run0 := by decide +kernel

private theorem box22604_6_gram24_run : box22604_6_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_6_gram24_run0 :=
  box22604_6_gram24_run0_eq

def box22604_6_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_6_gram24_checked : box22604_6_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_6_gram24_run (by decide +kernel)

def box22604_6_gram0 : Tree 12 := .split 13 0x2153715454713210a4962153a8b2718273518531649032802130 2 3 (44901604543701) box22604_6_gram1 box22604_6_gram24
private theorem box22604_6_gram0_checked : box22604_6_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_6_start = true :=
  Tree.checkToFrom_split_eq box22604_6_gram0_run box22604_6_gram0_left_eq box22604_6_gram0_right_eq box22604_6_gram1_checked box22604_6_gram24_checked

def box22604_6 : CoherenceTree 12 := .box box22604_6_gram0

theorem box22604_6_checked : box22604_6.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22604_6_gram0)
    box22604_6_start_eq box22604_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
