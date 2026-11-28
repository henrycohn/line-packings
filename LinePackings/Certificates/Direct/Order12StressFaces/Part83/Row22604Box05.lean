module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22604_5_start : Option (Grid 12) := box22604_5_startRows.map Grid.ofRows
private theorem box22604_5_start_eq : (some (angleStart row22604Pattern row22604Cuts (205635062673177, 206004498580110))) = box22604_5_start := by decide +kernel

private def box22604_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_start.bind (run row22604Orientation.signs 11 0x715421533210a4962153a8b273518531649032802130))).map Grid.toRows)
private def box22604_5_gram0_run0 : Option (Grid 12) := box22604_5_gram0_run0Rows.map Grid.ofRows
private theorem box22604_5_gram0_run0_eq : (box22604_5_start.bind (run row22604Orientation.signs 11 0x715421533210a4962153a8b273518531649032802130)) = box22604_5_gram0_run0 := by decide +kernel

private theorem box22604_5_gram0_run : box22604_5_start.bind (run row22604Orientation.signs 11 0x715421533210a4962153a8b273518531649032802130) = box22604_5_gram0_run0 :=
  box22604_5_gram0_run0_eq

private def box22604_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram0_run0 0 0 2 3 (43716459837880) false).map Grid.toRows)
private def box22604_5_gram0_left : Option (Grid 12) := box22604_5_gram0_leftRows.map Grid.ofRows
private theorem box22604_5_gram0_left_eq : splitChild? row22604Orientation.signs box22604_5_gram0_run0 0 0 2 3 (43716459837880) false = box22604_5_gram0_left := by decide +kernel

private def box22604_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram0_run0 0 0 2 3 (43716459837880) true).map Grid.toRows)
private def box22604_5_gram0_right : Option (Grid 12) := box22604_5_gram0_rightRows.map Grid.ofRows
private theorem box22604_5_gram0_right_eq : splitChild? row22604Orientation.signs box22604_5_gram0_run0 0 0 2 3 (43716459837880) true = box22604_5_gram0_right := by decide +kernel

private def box22604_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_5_gram1_run0 : Option (Grid 12) := box22604_5_gram1_run0Rows.map Grid.ofRows
private theorem box22604_5_gram1_run0_eq : (box22604_5_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_5_gram1_run0 := by decide +kernel

private theorem box22604_5_gram1_run : box22604_5_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_5_gram1_run0 :=
  box22604_5_gram1_run0_eq

private def box22604_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram1_run0 0 0 0 9 (42865633287014) false).map Grid.toRows)
private def box22604_5_gram1_left : Option (Grid 12) := box22604_5_gram1_leftRows.map Grid.ofRows
private theorem box22604_5_gram1_left_eq : splitChild? row22604Orientation.signs box22604_5_gram1_run0 0 0 0 9 (42865633287014) false = box22604_5_gram1_left := by decide +kernel

private def box22604_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram1_run0 0 0 0 9 (42865633287014) true).map Grid.toRows)
private def box22604_5_gram1_right : Option (Grid 12) := box22604_5_gram1_rightRows.map Grid.ofRows
private theorem box22604_5_gram1_right_eq : splitChild? row22604Orientation.signs box22604_5_gram1_run0 0 0 0 9 (42865633287014) true = box22604_5_gram1_right := by decide +kernel

private def box22604_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram1_left.bind (run row22604Orientation.signs 6 0x654054716174849364904390))).map Grid.toRows)
private def box22604_5_gram2_run0 : Option (Grid 12) := box22604_5_gram2_run0Rows.map Grid.ofRows
private theorem box22604_5_gram2_run0_eq : (box22604_5_gram1_left.bind (run row22604Orientation.signs 6 0x654054716174849364904390)) = box22604_5_gram2_run0 := by decide +kernel

private theorem box22604_5_gram2_run : box22604_5_gram1_left.bind (run row22604Orientation.signs 6 0x654054716174849364904390) = box22604_5_gram2_run0 :=
  box22604_5_gram2_run0_eq

private def box22604_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram2_run0 0 0 2 3 (31350007037783) false).map Grid.toRows)
private def box22604_5_gram2_left : Option (Grid 12) := box22604_5_gram2_leftRows.map Grid.ofRows
private theorem box22604_5_gram2_left_eq : splitChild? row22604Orientation.signs box22604_5_gram2_run0 0 0 2 3 (31350007037783) false = box22604_5_gram2_left := by decide +kernel

private def box22604_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram2_run0 0 0 2 3 (31350007037783) true).map Grid.toRows)
private def box22604_5_gram2_right : Option (Grid 12) := box22604_5_gram2_rightRows.map Grid.ofRows
private theorem box22604_5_gram2_right_eq : splitChild? row22604Orientation.signs box22604_5_gram2_run0 0 0 2 3 (31350007037783) true = box22604_5_gram2_right := by decide +kernel

private def box22604_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130))).map Grid.toRows)
private def box22604_5_gram3_run0 : Option (Grid 12) := box22604_5_gram3_run0Rows.map Grid.ofRows
private theorem box22604_5_gram3_run0_eq : (box22604_5_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130)) = box22604_5_gram3_run0 := by decide +kernel

private theorem box22604_5_gram3_run : box22604_5_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130) = box22604_5_gram3_run0 :=
  box22604_5_gram3_run0_eq

private def box22604_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram3_run0 0 0 0 9 (30924593762350) false).map Grid.toRows)
private def box22604_5_gram3_left : Option (Grid 12) := box22604_5_gram3_leftRows.map Grid.ofRows
private theorem box22604_5_gram3_left_eq : splitChild? row22604Orientation.signs box22604_5_gram3_run0 0 0 0 9 (30924593762350) false = box22604_5_gram3_left := by decide +kernel

private def box22604_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram3_run0 0 0 0 9 (30924593762350) true).map Grid.toRows)
private def box22604_5_gram3_right : Option (Grid 12) := box22604_5_gram3_rightRows.map Grid.ofRows
private theorem box22604_5_gram3_right_eq : splitChild? row22604Orientation.signs box22604_5_gram3_run0 0 0 0 9 (30924593762350) true = box22604_5_gram3_right := by decide +kernel

private def box22604_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram3_left.bind (run row22604Orientation.signs 32 0xb28785a68296809673647164928365827642873242318721649043909860426098308296809695867364716492836582764285328132803242314031649043909860426098308296809692834362803242314031649043909860983082968096928343628032423140316490439098308296809643624231403164904390983043628032423140317320951070949764809392839863436242316490639043906190916092309130))).map Grid.toRows)
private def box22604_5_gram4_run0 : Option (Grid 12) := box22604_5_gram4_run0Rows.map Grid.ofRows
private theorem box22604_5_gram4_run0_eq : (box22604_5_gram3_left.bind (run row22604Orientation.signs 32 0xb28785a68296809673647164928365827642873242318721649043909860426098308296809695867364716492836582764285328132803242314031649043909860426098308296809692834362803242314031649043909860983082968096928343628032423140316490439098308296809643624231403164904390983043628032423140317320951070949764809392839863436242316490639043906190916092309130)) = box22604_5_gram4_run0 := by decide +kernel

private def box22604_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram4_run0.bind (run row22604Orientation.signs 32 0xb28785a682968096736471649283658276428732423187216490439098604260983082968096958673647164928365827642853281328032423140316490439098604260983082968096928343628032423140316490439098609830829680969283436280324231))).map Grid.toRows)
private def box22604_5_gram4_run32 : Option (Grid 12) := box22604_5_gram4_run32Rows.map Grid.ofRows
private theorem box22604_5_gram4_run32_eq : (box22604_5_gram4_run0.bind (run row22604Orientation.signs 32 0xb28785a682968096736471649283658276428732423187216490439098604260983082968096958673647164928365827642853281328032423140316490439098604260983082968096928343628032423140316490439098609830829680969283436280324231)) = box22604_5_gram4_run32 := by decide +kernel

private def box22604_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram4_run32.bind (run row22604Orientation.signs 20 0xb28785a6829680967364716492836582764287324231872164904390986042609830829680969586))).map Grid.toRows)
private def box22604_5_gram4_run64 : Option (Grid 12) := box22604_5_gram4_run64Rows.map Grid.ofRows
private theorem box22604_5_gram4_run64_eq : (box22604_5_gram4_run32.bind (run row22604Orientation.signs 20 0xb28785a6829680967364716492836582764287324231872164904390986042609830829680969586)) = box22604_5_gram4_run64 := by decide +kernel

private theorem box22604_5_gram4_run : box22604_5_gram3_left.bind (run row22604Orientation.signs 84 0xb28785a68296809673647164928365827642873242318721649043909860426098308296809695867364716492836582764285328132803242314031649043909860426098308296809692834362803242314031649043909860983082968096928343628032423140316490439098308296809643624231403164904390983043628032423140317320951070949764809392839863436242316490639043906190916092309130) = box22604_5_gram4_run64 :=
  run_from_eq row22604Orientation.signs 32 52 0xb28785a68296809673647164928365827642873242318721649043909860426098308296809695867364716492836582764285328132803242314031649043909860426098308296809692834362803242314031649043909860983082968096928343628032423140316490439098308296809643624231403164904390983043628032423140317320951070949764809392839863436242316490639043906190916092309130 box22604_5_gram4_run0_eq (run_from_eq row22604Orientation.signs 32 20 0xb28785a682968096736471649283658276428732423187216490439098604260983082968096958673647164928365827642853281328032423140316490439098604260983082968096928343628032423140316490439098609830829680969283436280324231 box22604_5_gram4_run32_eq (box22604_5_gram4_run64_eq))

private def box22604_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram4_run64 0 0 2 3 (25166780637734) false).map Grid.toRows)
private def box22604_5_gram4_left : Option (Grid 12) := box22604_5_gram4_leftRows.map Grid.ofRows
private theorem box22604_5_gram4_left_eq : splitChild? row22604Orientation.signs box22604_5_gram4_run64 0 0 2 3 (25166780637734) false = box22604_5_gram4_left := by decide +kernel

private def box22604_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram4_run64 0 0 2 3 (25166780637734) true).map Grid.toRows)
private def box22604_5_gram4_right : Option (Grid 12) := box22604_5_gram4_rightRows.map Grid.ofRows
private theorem box22604_5_gram4_right_eq : splitChild? row22604Orientation.signs box22604_5_gram4_run64 0 0 2 3 (25166780637734) true = box22604_5_gram4_right := by decide +kernel

private def box22604_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram4_left.bind (run row22604Orientation.signs 32 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582b382a362b53285327532732198309510a89682969586a275736471649283b27398636582b3826352615276428532753280324231732150214260983092302130))).map Grid.toRows)
private def box22604_5_gram5_run0 : Option (Grid 12) := box22604_5_gram5_run0Rows.map Grid.ofRows
private theorem box22604_5_gram5_run0_eq : (box22604_5_gram4_left.bind (run row22604Orientation.signs 32 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582b382a362b53285327532732198309510a89682969586a275736471649283b27398636582b3826352615276428532753280324231732150214260983092302130)) = box22604_5_gram5_run0 := by decide +kernel

private def box22604_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram5_run0.bind (run row22604Orientation.signs 14 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582))).map Grid.toRows)
private def box22604_5_gram5_run32 : Option (Grid 12) := box22604_5_gram5_run32Rows.map Grid.ofRows
private theorem box22604_5_gram5_run32_eq : (box22604_5_gram5_run0.bind (run row22604Orientation.signs 14 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582)) = box22604_5_gram5_run32 := by decide +kernel

private theorem box22604_5_gram5_run : box22604_5_gram4_left.bind (run row22604Orientation.signs 46 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582b382a362b53285327532732198309510a89682969586a275736471649283b27398636582b3826352615276428532753280324231732150214260983092302130) = box22604_5_gram5_run32 :=
  run_from_eq row22604Orientation.signs 32 14 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582b382a362b53285327532732198309510a89682969586a275736471649283b27398636582b3826352615276428532753280324231732150214260983092302130 box22604_5_gram5_run0_eq (box22604_5_gram5_run32_eq)

def box22604_5_gram5 : Tree 12 := .close 46 0x85a6a895a83285baa8b9a3b882969586b9a5a265b9839283b5736582b382a362b53285327532732198309510a89682969586a275736471649283b27398636582b3826352615276428532753280324231732150214260983092302130
private theorem box22604_5_gram5_checked : box22604_5_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box22604_5_gram5_run (by decide +kernel)

private def box22604_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram4_right.bind (run row22604Orientation.signs 16 0x86a5a895a9856584856484939863954343626342853284325431423153212130))).map Grid.toRows)
private def box22604_5_gram6_run0 : Option (Grid 12) := box22604_5_gram6_run0Rows.map Grid.ofRows
private theorem box22604_5_gram6_run0_eq : (box22604_5_gram4_right.bind (run row22604Orientation.signs 16 0x86a5a895a9856584856484939863954343626342853284325431423153212130)) = box22604_5_gram6_run0 := by decide +kernel

private theorem box22604_5_gram6_run : box22604_5_gram4_right.bind (run row22604Orientation.signs 16 0x86a5a895a9856584856484939863954343626342853284325431423153212130) = box22604_5_gram6_run0 :=
  box22604_5_gram6_run0_eq

def box22604_5_gram6 : Tree 12 := .close 16 0x86a5a895a9856584856484939863954343626342853284325431423153212130
private theorem box22604_5_gram6_checked : box22604_5_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram6_run (by decide +kernel)

def box22604_5_gram4 : Tree 12 := .split 84 0xb28785a68296809673647164928365827642873242318721649043909860426098308296809695867364716492836582764285328132803242314031649043909860426098308296809692834362803242314031649043909860983082968096928343628032423140316490439098308296809643624231403164904390983043628032423140317320951070949764809392839863436242316490639043906190916092309130 2 3 (25166780637734) box22604_5_gram5 box22604_5_gram6
private theorem box22604_5_gram4_checked : box22604_5_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram4_run box22604_5_gram4_left_eq box22604_5_gram4_right_eq box22604_5_gram5_checked box22604_5_gram6_checked

private def box22604_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram3_right.bind (run row22604Orientation.signs 25 0x4031719497649562813254719741923150216490439071949741403171946193439191307320709497646490639043909160))).map Grid.toRows)
private def box22604_5_gram7_run0 : Option (Grid 12) := box22604_5_gram7_run0Rows.map Grid.ofRows
private theorem box22604_5_gram7_run0_eq : (box22604_5_gram3_right.bind (run row22604Orientation.signs 25 0x4031719497649562813254719741923150216490439071949741403171946193439191307320709497646490639043909160)) = box22604_5_gram7_run0 := by decide +kernel

private theorem box22604_5_gram7_run : box22604_5_gram3_right.bind (run row22604Orientation.signs 25 0x4031719497649562813254719741923150216490439071949741403171946193439191307320709497646490639043909160) = box22604_5_gram7_run0 :=
  box22604_5_gram7_run0_eq

private def box22604_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram7_run0 0 0 2 3 (25166780637734) false).map Grid.toRows)
private def box22604_5_gram7_left : Option (Grid 12) := box22604_5_gram7_leftRows.map Grid.ofRows
private theorem box22604_5_gram7_left_eq : splitChild? row22604Orientation.signs box22604_5_gram7_run0 0 0 2 3 (25166780637734) false = box22604_5_gram7_left := by decide +kernel

private def box22604_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram7_run0 0 0 2 3 (25166780637734) true).map Grid.toRows)
private def box22604_5_gram7_right : Option (Grid 12) := box22604_5_gram7_rightRows.map Grid.ofRows
private theorem box22604_5_gram7_right_eq : splitChild? row22604Orientation.signs box22604_5_gram7_run0 0 0 2 3 (25166780637734) true = box22604_5_gram7_right := by decide +kernel

private def box22604_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram7_left.bind (run row22604Orientation.signs 7 0xb175635275328032732150212130))).map Grid.toRows)
private def box22604_5_gram8_run0 : Option (Grid 12) := box22604_5_gram8_run0Rows.map Grid.ofRows
private theorem box22604_5_gram8_run0_eq : (box22604_5_gram7_left.bind (run row22604Orientation.signs 7 0xb175635275328032732150212130)) = box22604_5_gram8_run0 := by decide +kernel

private theorem box22604_5_gram8_run : box22604_5_gram7_left.bind (run row22604Orientation.signs 7 0xb175635275328032732150212130) = box22604_5_gram8_run0 :=
  box22604_5_gram8_run0_eq

private def box22604_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram8_run0 0 0 0 9 (36895113524682) false).map Grid.toRows)
private def box22604_5_gram8_left : Option (Grid 12) := box22604_5_gram8_leftRows.map Grid.ofRows
private theorem box22604_5_gram8_left_eq : splitChild? row22604Orientation.signs box22604_5_gram8_run0 0 0 0 9 (36895113524682) false = box22604_5_gram8_left := by decide +kernel

private def box22604_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram8_run0 0 0 0 9 (36895113524682) true).map Grid.toRows)
private def box22604_5_gram8_right : Option (Grid 12) := box22604_5_gram8_rightRows.map Grid.ofRows
private theorem box22604_5_gram8_right_eq : splitChild? row22604Orientation.signs box22604_5_gram8_run0 0 0 0 9 (36895113524682) true = box22604_5_gram8_right := by decide +kernel

private def box22604_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram8_left.bind (run row22604Orientation.signs 32 0x85a6a89595415431439085a6a876a79585327532657197419541543140318721762143908296719497647364819361939863956297414031649063904390983092309130))).map Grid.toRows)
private def box22604_5_gram9_run0 : Option (Grid 12) := box22604_5_gram9_run0Rows.map Grid.ofRows
private theorem box22604_5_gram9_run0_eq : (box22604_5_gram8_left.bind (run row22604Orientation.signs 32 0x85a6a89595415431439085a6a876a79585327532657197419541543140318721762143908296719497647364819361939863956297414031649063904390983092309130)) = box22604_5_gram9_run0 := by decide +kernel

private def box22604_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram9_run0.bind (run row22604Orientation.signs 2 0x85a6a895))).map Grid.toRows)
private def box22604_5_gram9_run32 : Option (Grid 12) := box22604_5_gram9_run32Rows.map Grid.ofRows
private theorem box22604_5_gram9_run32_eq : (box22604_5_gram9_run0.bind (run row22604Orientation.signs 2 0x85a6a895)) = box22604_5_gram9_run32 := by decide +kernel

private theorem box22604_5_gram9_run : box22604_5_gram8_left.bind (run row22604Orientation.signs 34 0x85a6a89595415431439085a6a876a79585327532657197419541543140318721762143908296719497647364819361939863956297414031649063904390983092309130) = box22604_5_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 2 0x85a6a89595415431439085a6a876a79585327532657197419541543140318721762143908296719497647364819361939863956297414031649063904390983092309130 box22604_5_gram9_run0_eq (box22604_5_gram9_run32_eq)

def box22604_5_gram9 : Tree 12 := .close 34 0x85a6a89595415431439085a6a876a79585327532657197419541543140318721762143908296719497647364819361939863956297414031649063904390983092309130
private theorem box22604_5_gram9_checked : box22604_5_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22604_5_gram9_run (by decide +kernel)

private def box22604_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram8_right.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a05197419541543142314031762143908296a17571949830a79597648132803254719741954154314031872164904390829671949764619398639562974192314031649063904390983092309130))).map Grid.toRows)
private def box22604_5_gram10_run0 : Option (Grid 12) := box22604_5_gram10_run0Rows.map Grid.ofRows
private theorem box22604_5_gram10_run0_eq : (box22604_5_gram8_right.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a05197419541543142314031762143908296a17571949830a79597648132803254719741954154314031872164904390829671949764619398639562974192314031649063904390983092309130)) = box22604_5_gram10_run0 := by decide +kernel

private def box22604_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram10_run0.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a051974195415431423140317621))).map Grid.toRows)
private def box22604_5_gram10_run32 : Option (Grid 12) := box22604_5_gram10_run32Rows.map Grid.ofRows
private theorem box22604_5_gram10_run32_eq : (box22604_5_gram10_run0.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a051974195415431423140317621)) = box22604_5_gram10_run32 := by decide +kernel

private def box22604_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram10_run32.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a6))).map Grid.toRows)
private def box22604_5_gram10_run64 : Option (Grid 12) := box22604_5_gram10_run64Rows.map Grid.ofRows
private theorem box22604_5_gram10_run64_eq : (box22604_5_gram10_run32.bind (run row22604Orientation.signs 32 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a6)) = box22604_5_gram10_run64 := by decide +kernel

private def box22604_5_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram10_run64.bind (run row22604Orientation.signs 20 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b132954173415431))).map Grid.toRows)
private def box22604_5_gram10_run96 : Option (Grid 12) := box22604_5_gram10_run96Rows.map Grid.ofRows
private theorem box22604_5_gram10_run96_eq : (box22604_5_gram10_run64.bind (run row22604Orientation.signs 20 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b132954173415431)) = box22604_5_gram10_run96 := by decide +kernel

private theorem box22604_5_gram10_run : box22604_5_gram8_right.bind (run row22604Orientation.signs 116 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a05197419541543142314031762143908296a17571949830a79597648132803254719741954154314031872164904390829671949764619398639562974192314031649063904390983092309130) = box22604_5_gram10_run96 :=
  run_from_eq row22604Orientation.signs 32 84 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a05197419541543142314031762143908296a17571949830a79597648132803254719741954154314031872164904390829671949764619398639562974192314031649063904390983092309130 box22604_5_gram10_run0_eq (run_from_eq row22604Orientation.signs 32 52 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a051974195415431423140317621 box22604_5_gram10_run32_eq (run_from_eq row22604Orientation.signs 32 20 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a6 box22604_5_gram10_run64_eq (box22604_5_gram10_run96_eq)))

def box22604_5_gram10 : Tree 12 := .close 116 0x85bab5a9a8b6b986b974b573b453b382b681b671b271b5a9b975b375b175b974b1329541734154314390b5a9b485b97484619741954154314031439085a6b4857194a864b983b382b5328532b43284328132547197415341543142314031a49043906540b28785a68296a0957194a864b38254718761846197419541543140317621a490439065409830b287a095719484328132803254718761a05197419541543142314031762143908296a17571949830a79597648132803254719741954154314031872164904390829671949764619398639562974192314031649063904390983092309130
private theorem box22604_5_gram10_checked : box22604_5_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram10_run (by decide +kernel)

def box22604_5_gram8 : Tree 12 := .split 7 0xb175635275328032732150212130 0 9 (36895113524682) box22604_5_gram9 box22604_5_gram10
private theorem box22604_5_gram8_checked : box22604_5_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram8_run box22604_5_gram8_left_eq box22604_5_gram8_right_eq box22604_5_gram9_checked box22604_5_gram10_checked

private def box22604_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram7_right.bind (run row22604Orientation.signs 32 0xa685853232516521a890a980986098302130612085a682968096a876a795a09565936193986397532153956263529832753280323251953192318721762173215321502165402130))).map Grid.toRows)
private def box22604_5_gram11_run0 : Option (Grid 12) := box22604_5_gram11_run0Rows.map Grid.ofRows
private theorem box22604_5_gram11_run0_eq : (box22604_5_gram7_right.bind (run row22604Orientation.signs 32 0xa685853232516521a890a980986098302130612085a682968096a876a795a09565936193986397532153956263529832753280323251953192318721762173215321502165402130)) = box22604_5_gram11_run0 := by decide +kernel

private def box22604_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram11_run0.bind (run row22604Orientation.signs 4 0xa685853232516521))).map Grid.toRows)
private def box22604_5_gram11_run32 : Option (Grid 12) := box22604_5_gram11_run32Rows.map Grid.ofRows
private theorem box22604_5_gram11_run32_eq : (box22604_5_gram11_run0.bind (run row22604Orientation.signs 4 0xa685853232516521)) = box22604_5_gram11_run32 := by decide +kernel

private theorem box22604_5_gram11_run : box22604_5_gram7_right.bind (run row22604Orientation.signs 36 0xa685853232516521a890a980986098302130612085a682968096a876a795a09565936193986397532153956263529832753280323251953192318721762173215321502165402130) = box22604_5_gram11_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0xa685853232516521a890a980986098302130612085a682968096a876a795a09565936193986397532153956263529832753280323251953192318721762173215321502165402130 box22604_5_gram11_run0_eq (box22604_5_gram11_run32_eq)

def box22604_5_gram11 : Tree 12 := .close 36 0xa685853232516521a890a980986098302130612085a682968096a876a795a09565936193986397532153956263529832753280323251953192318721762173215321502165402130
private theorem box22604_5_gram11_checked : box22604_5_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram11_run (by decide +kernel)

def box22604_5_gram7 : Tree 12 := .split 25 0x4031719497649562813254719741923150216490439071949741403171946193439191307320709497646490639043909160 2 3 (25166780637734) box22604_5_gram8 box22604_5_gram11
private theorem box22604_5_gram7_checked : box22604_5_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_5_gram7_run box22604_5_gram7_left_eq box22604_5_gram7_right_eq box22604_5_gram8_checked box22604_5_gram11_checked

def box22604_5_gram3 : Tree 12 := .split 4 0x6152215363522130 0 9 (30924593762350) box22604_5_gram4 box22604_5_gram7
private theorem box22604_5_gram3_checked : box22604_5_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram3_run box22604_5_gram3_left_eq box22604_5_gram3_right_eq box22604_5_gram4_checked box22604_5_gram7_checked

private def box22604_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_5_gram12_run0 : Option (Grid 12) := box22604_5_gram12_run0Rows.map Grid.ofRows
private theorem box22604_5_gram12_run0_eq : (box22604_5_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_5_gram12_run0 := by decide +kernel

private theorem box22604_5_gram12_run : box22604_5_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_5_gram12_run0 :=
  box22604_5_gram12_run0_eq

def box22604_5_gram12 : Tree 12 := .close 2 0x50212130
private theorem box22604_5_gram12_checked : box22604_5_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram12_run (by decide +kernel)

def box22604_5_gram2 : Tree 12 := .split 6 0x654054716174849364904390 2 3 (31350007037783) box22604_5_gram3 box22604_5_gram12
private theorem box22604_5_gram2_checked : box22604_5_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram2_run box22604_5_gram2_left_eq box22604_5_gram2_right_eq box22604_5_gram3_checked box22604_5_gram12_checked

private def box22604_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram1_right.bind (run row22604Orientation.signs 5 0x71944391913097649140))).map Grid.toRows)
private def box22604_5_gram13_run0 : Option (Grid 12) := box22604_5_gram13_run0Rows.map Grid.ofRows
private theorem box22604_5_gram13_run0_eq : (box22604_5_gram1_right.bind (run row22604Orientation.signs 5 0x71944391913097649140)) = box22604_5_gram13_run0 := by decide +kernel

private theorem box22604_5_gram13_run : box22604_5_gram1_right.bind (run row22604Orientation.signs 5 0x71944391913097649140) = box22604_5_gram13_run0 :=
  box22604_5_gram13_run0_eq

private def box22604_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram13_run0 0 0 2 3 (31350007037783) false).map Grid.toRows)
private def box22604_5_gram13_left : Option (Grid 12) := box22604_5_gram13_leftRows.map Grid.ofRows
private theorem box22604_5_gram13_left_eq : splitChild? row22604Orientation.signs box22604_5_gram13_run0 0 0 2 3 (31350007037783) false = box22604_5_gram13_left := by decide +kernel

private def box22604_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram13_run0 0 0 2 3 (31350007037783) true).map Grid.toRows)
private def box22604_5_gram13_right : Option (Grid 12) := box22604_5_gram13_rightRows.map Grid.ofRows
private theorem box22604_5_gram13_right_eq : splitChild? row22604Orientation.signs box22604_5_gram13_run0 0 0 2 3 (31350007037783) true = box22604_5_gram13_right := by decide +kernel

private def box22604_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram13_left.bind (run row22604Orientation.signs 6 0x435185327532803254717341))).map Grid.toRows)
private def box22604_5_gram14_run0 : Option (Grid 12) := box22604_5_gram14_run0Rows.map Grid.ofRows
private theorem box22604_5_gram14_run0_eq : (box22604_5_gram13_left.bind (run row22604Orientation.signs 6 0x435185327532803254717341)) = box22604_5_gram14_run0 := by decide +kernel

private theorem box22604_5_gram14_run : box22604_5_gram13_left.bind (run row22604Orientation.signs 6 0x435185327532803254717341) = box22604_5_gram14_run0 :=
  box22604_5_gram14_run0_eq

private def box22604_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram14_run0 0 0 0 9 (54806672811678) false).map Grid.toRows)
private def box22604_5_gram14_left : Option (Grid 12) := box22604_5_gram14_leftRows.map Grid.ofRows
private theorem box22604_5_gram14_left_eq : splitChild? row22604Orientation.signs box22604_5_gram14_run0 0 0 0 9 (54806672811678) false = box22604_5_gram14_left := by decide +kernel

private def box22604_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram14_run0 0 0 0 9 (54806672811678) true).map Grid.toRows)
private def box22604_5_gram14_right : Option (Grid 12) := box22604_5_gram14_rightRows.map Grid.ofRows
private theorem box22604_5_gram14_right_eq : splitChild? row22604Orientation.signs box22604_5_gram14_run0 0 0 0 9 (54806672811678) true = box22604_5_gram14_right := by decide +kernel

private def box22604_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram14_left.bind (run row22604Orientation.signs 5 0x71949764954164909130))).map Grid.toRows)
private def box22604_5_gram15_run0 : Option (Grid 12) := box22604_5_gram15_run0Rows.map Grid.ofRows
private theorem box22604_5_gram15_run0_eq : (box22604_5_gram14_left.bind (run row22604Orientation.signs 5 0x71949764954164909130)) = box22604_5_gram15_run0 := by decide +kernel

private theorem box22604_5_gram15_run : box22604_5_gram14_left.bind (run row22604Orientation.signs 5 0x71949764954164909130) = box22604_5_gram15_run0 :=
  box22604_5_gram15_run0_eq

private def box22604_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram15_run0 0 0 2 3 (25166780637734) false).map Grid.toRows)
private def box22604_5_gram15_left : Option (Grid 12) := box22604_5_gram15_leftRows.map Grid.ofRows
private theorem box22604_5_gram15_left_eq : splitChild? row22604Orientation.signs box22604_5_gram15_run0 0 0 2 3 (25166780637734) false = box22604_5_gram15_left := by decide +kernel

private def box22604_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram15_run0 0 0 2 3 (25166780637734) true).map Grid.toRows)
private def box22604_5_gram15_right : Option (Grid 12) := box22604_5_gram15_rightRows.map Grid.ofRows
private theorem box22604_5_gram15_right_eq : splitChild? row22604Orientation.signs box22604_5_gram15_run0 0 0 2 3 (25166780637734) true = box22604_5_gram15_right := by decide +kernel

private def box22604_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram15_left.bind (run row22604Orientation.signs 17 0xa36240314390a2754031439063528532753280325471403173215021439065402130))).map Grid.toRows)
private def box22604_5_gram16_run0 : Option (Grid 12) := box22604_5_gram16_run0Rows.map Grid.ofRows
private theorem box22604_5_gram16_run0_eq : (box22604_5_gram15_left.bind (run row22604Orientation.signs 17 0xa36240314390a2754031439063528532753280325471403173215021439065402130)) = box22604_5_gram16_run0 := by decide +kernel

private theorem box22604_5_gram16_run : box22604_5_gram15_left.bind (run row22604Orientation.signs 17 0xa36240314390a2754031439063528532753280325471403173215021439065402130) = box22604_5_gram16_run0 :=
  box22604_5_gram16_run0_eq

private def box22604_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram16_run0 0 0 0 9 (48836153049346) false).map Grid.toRows)
private def box22604_5_gram16_left : Option (Grid 12) := box22604_5_gram16_leftRows.map Grid.ofRows
private theorem box22604_5_gram16_left_eq : splitChild? row22604Orientation.signs box22604_5_gram16_run0 0 0 0 9 (48836153049346) false = box22604_5_gram16_left := by decide +kernel

private def box22604_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_5_gram16_run0 0 0 0 9 (48836153049346) true).map Grid.toRows)
private def box22604_5_gram16_right : Option (Grid 12) := box22604_5_gram16_rightRows.map Grid.ofRows
private theorem box22604_5_gram16_right_eq : splitChild? row22604Orientation.signs box22604_5_gram16_run0 0 0 0 9 (48836153049346) true = box22604_5_gram16_right := by decide +kernel

private def box22604_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram16_left.bind (run row22604Orientation.signs 23 0x835285a6829698a5a890654085a6a095a052547195415431403143906540a2967194974140316490439092309130))).map Grid.toRows)
private def box22604_5_gram17_run0 : Option (Grid 12) := box22604_5_gram17_run0Rows.map Grid.ofRows
private theorem box22604_5_gram17_run0_eq : (box22604_5_gram16_left.bind (run row22604Orientation.signs 23 0x835285a6829698a5a890654085a6a095a052547195415431403143906540a2967194974140316490439092309130)) = box22604_5_gram17_run0 := by decide +kernel

private theorem box22604_5_gram17_run : box22604_5_gram16_left.bind (run row22604Orientation.signs 23 0x835285a6829698a5a890654085a6a095a052547195415431403143906540a2967194974140316490439092309130) = box22604_5_gram17_run0 :=
  box22604_5_gram17_run0_eq

def box22604_5_gram17 : Tree 12 := .close 23 0x835285a6829698a5a890654085a6a095a052547195415431403143906540a2967194974140316490439092309130
private theorem box22604_5_gram17_checked : box22604_5_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box22604_5_gram17_run (by decide +kernel)

private def box22604_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram16_right.bind (run row22604Orientation.signs 32 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b9749764b983a8b2b382a352a052974195415341543176214390b287a296b47571949764619398328732b53297417341543192314031649063904390983092309130))).map Grid.toRows)
private def box22604_5_gram18_run0 : Option (Grid 12) := box22604_5_gram18_run0Rows.map Grid.ofRows
private theorem box22604_5_gram18_run0_eq : (box22604_5_gram16_right.bind (run row22604Orientation.signs 32 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b9749764b983a8b2b382a352a052974195415341543176214390b287a296b47571949764619398328732b53297417341543192314031649063904390983092309130)) = box22604_5_gram18_run0 := by decide +kernel

private def box22604_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram18_run0.bind (run row22604Orientation.signs 13 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b974))).map Grid.toRows)
private def box22604_5_gram18_run32 : Option (Grid 12) := box22604_5_gram18_run32Rows.map Grid.ofRows
private theorem box22604_5_gram18_run32_eq : (box22604_5_gram18_run0.bind (run row22604Orientation.signs 13 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b974)) = box22604_5_gram18_run32 := by decide +kernel

private theorem box22604_5_gram18_run : box22604_5_gram16_right.bind (run row22604Orientation.signs 45 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b9749764b983a8b2b382a352a052974195415341543176214390b287a296b47571949764619398328732b53297417341543192314031649063904390983092309130) = box22604_5_gram18_run32 :=
  run_from_eq row22604Orientation.signs 32 13 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b9749764b983a8b2b382a352a052974195415341543176214390b287a296b47571949764619398328732b53297417341543192314031649063904390983092309130 box22604_5_gram18_run0_eq (box22604_5_gram18_run32_eq)

def box22604_5_gram18 : Tree 12 := .close 45 0xa92092a5a285a275a283a89085bab5a9a386a795a395a095b9749764b983a8b2b382a352a052974195415341543176214390b287a296b47571949764619398328732b53297417341543192314031649063904390983092309130
private theorem box22604_5_gram18_checked : box22604_5_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram18_run (by decide +kernel)

def box22604_5_gram16 : Tree 12 := .split 17 0xa36240314390a2754031439063528532753280325471403173215021439065402130 0 9 (48836153049346) box22604_5_gram17 box22604_5_gram18
private theorem box22604_5_gram16_checked : box22604_5_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram16_run box22604_5_gram16_left_eq box22604_5_gram16_right_eq box22604_5_gram17_checked box22604_5_gram18_checked

private def box22604_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram15_right.bind (run row22604Orientation.signs 22 0x98a5859395318521532198a0a890a980986021308296a0952153983281328032325195319231532150212130))).map Grid.toRows)
private def box22604_5_gram19_run0 : Option (Grid 12) := box22604_5_gram19_run0Rows.map Grid.ofRows
private theorem box22604_5_gram19_run0_eq : (box22604_5_gram15_right.bind (run row22604Orientation.signs 22 0x98a5859395318521532198a0a890a980986021308296a0952153983281328032325195319231532150212130)) = box22604_5_gram19_run0 := by decide +kernel

private theorem box22604_5_gram19_run : box22604_5_gram15_right.bind (run row22604Orientation.signs 22 0x98a5859395318521532198a0a890a980986021308296a0952153983281328032325195319231532150212130) = box22604_5_gram19_run0 :=
  box22604_5_gram19_run0_eq

def box22604_5_gram19 : Tree 12 := .close 22 0x98a5859395318521532198a0a890a980986021308296a0952153983281328032325195319231532150212130
private theorem box22604_5_gram19_checked : box22604_5_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram19_run (by decide +kernel)

def box22604_5_gram15 : Tree 12 := .split 5 0x71949764954164909130 2 3 (25166780637734) box22604_5_gram16 box22604_5_gram19
private theorem box22604_5_gram15_checked : box22604_5_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram15_run box22604_5_gram15_left_eq box22604_5_gram15_right_eq box22604_5_gram16_checked box22604_5_gram19_checked

private def box22604_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram14_right.bind (run row22604Orientation.signs 32 0x825385a6a890a095a0529541543150314390a27554715341403143906540a79571945471435197419541543150314031439071949753547143519741954173415341543140314390719497535471974195417341534154314031a296719497534391974195417341534154316490439092309130))).map Grid.toRows)
private def box22604_5_gram20_run0 : Option (Grid 12) := box22604_5_gram20_run0Rows.map Grid.ofRows
private theorem box22604_5_gram20_run0_eq : (box22604_5_gram14_right.bind (run row22604Orientation.signs 32 0x825385a6a890a095a0529541543150314390a27554715341403143906540a79571945471435197419541543150314031439071949753547143519741954173415341543140314390719497535471974195417341534154314031a296719497534391974195417341534154316490439092309130)) = box22604_5_gram20_run0 := by decide +kernel

private def box22604_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram20_run0.bind (run row22604Orientation.signs 26 0x825385a6a890a095a0529541543150314390a27554715341403143906540a7957194547143519741954154315031403143907194))).map Grid.toRows)
private def box22604_5_gram20_run32 : Option (Grid 12) := box22604_5_gram20_run32Rows.map Grid.ofRows
private theorem box22604_5_gram20_run32_eq : (box22604_5_gram20_run0.bind (run row22604Orientation.signs 26 0x825385a6a890a095a0529541543150314390a27554715341403143906540a7957194547143519741954154315031403143907194)) = box22604_5_gram20_run32 := by decide +kernel

private theorem box22604_5_gram20_run : box22604_5_gram14_right.bind (run row22604Orientation.signs 58 0x825385a6a890a095a0529541543150314390a27554715341403143906540a79571945471435197419541543150314031439071949753547143519741954173415341543140314390719497535471974195417341534154314031a296719497534391974195417341534154316490439092309130) = box22604_5_gram20_run32 :=
  run_from_eq row22604Orientation.signs 32 26 0x825385a6a890a095a0529541543150314390a27554715341403143906540a79571945471435197419541543150314031439071949753547143519741954173415341543140314390719497535471974195417341534154314031a296719497534391974195417341534154316490439092309130 box22604_5_gram20_run0_eq (box22604_5_gram20_run32_eq)

def box22604_5_gram20 : Tree 12 := .close 58 0x825385a6a890a095a0529541543150314390a27554715341403143906540a79571945471435197419541543150314031439071949753547143519741954173415341543140314390719497535471974195417341534154314031a296719497534391974195417341534154316490439092309130
private theorem box22604_5_gram20_checked : box22604_5_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram20_run (by decide +kernel)

def box22604_5_gram14 : Tree 12 := .split 6 0x435185327532803254717341 0 9 (54806672811678) box22604_5_gram15 box22604_5_gram20
private theorem box22604_5_gram14_checked : box22604_5_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram14_run box22604_5_gram14_left_eq box22604_5_gram14_right_eq box22604_5_gram15_checked box22604_5_gram20_checked

private def box22604_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram13_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_5_gram21_run0 : Option (Grid 12) := box22604_5_gram21_run0Rows.map Grid.ofRows
private theorem box22604_5_gram21_run0_eq : (box22604_5_gram13_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_5_gram21_run0 := by decide +kernel

private theorem box22604_5_gram21_run : box22604_5_gram13_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_5_gram21_run0 :=
  box22604_5_gram21_run0_eq

def box22604_5_gram21 : Tree 12 := .close 2 0x50212130
private theorem box22604_5_gram21_checked : box22604_5_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram21_run (by decide +kernel)

def box22604_5_gram13 : Tree 12 := .split 5 0x71944391913097649140 2 3 (31350007037783) box22604_5_gram14 box22604_5_gram21
private theorem box22604_5_gram13_checked : box22604_5_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_5_gram13_run box22604_5_gram13_left_eq box22604_5_gram13_right_eq box22604_5_gram14_checked box22604_5_gram21_checked

def box22604_5_gram1 : Tree 12 := .split 2 0x50212130 0 9 (42865633287014) box22604_5_gram2 box22604_5_gram13
private theorem box22604_5_gram1_checked : box22604_5_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_5_gram1_run box22604_5_gram1_left_eq box22604_5_gram1_right_eq box22604_5_gram2_checked box22604_5_gram13_checked

private def box22604_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_5_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_5_gram22_run0 : Option (Grid 12) := box22604_5_gram22_run0Rows.map Grid.ofRows
private theorem box22604_5_gram22_run0_eq : (box22604_5_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_5_gram22_run0 := by decide +kernel

private theorem box22604_5_gram22_run : box22604_5_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_5_gram22_run0 :=
  box22604_5_gram22_run0_eq

def box22604_5_gram22 : Tree 12 := .close 1 0x3120
private theorem box22604_5_gram22_checked : box22604_5_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_5_gram22_run (by decide +kernel)

def box22604_5_gram0 : Tree 12 := .split 11 0x715421533210a4962153a8b273518531649032802130 2 3 (43716459837880) box22604_5_gram1 box22604_5_gram22
private theorem box22604_5_gram0_checked : box22604_5_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_5_start = true :=
  Tree.checkToFrom_split_eq box22604_5_gram0_run box22604_5_gram0_left_eq box22604_5_gram0_right_eq box22604_5_gram1_checked box22604_5_gram22_checked

def box22604_5 : CoherenceTree 12 := .box box22604_5_gram0

theorem box22604_5_checked : box22604_5.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22604_5_gram0)
    box22604_5_start_eq box22604_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
