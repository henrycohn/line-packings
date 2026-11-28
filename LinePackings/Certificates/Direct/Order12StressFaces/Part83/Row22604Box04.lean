module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box22604_4_start : Option (Grid 12) := box22604_4_startRows.map Grid.ofRows
private theorem box22604_4_start_eq : (some (angleStart row22604Pattern row22604Cuts (205265626766245, 205635062673177))) = box22604_4_start := by decide +kernel

private def box22604_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_start.bind (run row22604Orientation.signs 10 0x715421533210a496215373518531649032802130))).map Grid.toRows)
private def box22604_4_gram0_run0 : Option (Grid 12) := box22604_4_gram0_run0Rows.map Grid.ofRows
private theorem box22604_4_gram0_run0_eq : (box22604_4_start.bind (run row22604Orientation.signs 10 0x715421533210a496215373518531649032802130)) = box22604_4_gram0_run0 := by decide +kernel

private theorem box22604_4_gram0_run : box22604_4_start.bind (run row22604Orientation.signs 10 0x715421533210a496215373518531649032802130) = box22604_4_gram0_run0 :=
  box22604_4_gram0_run0_eq

private def box22604_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram0_run0 0 0 2 3 (42535505476233) false).map Grid.toRows)
private def box22604_4_gram0_left : Option (Grid 12) := box22604_4_gram0_leftRows.map Grid.ofRows
private theorem box22604_4_gram0_left_eq : splitChild? row22604Orientation.signs box22604_4_gram0_run0 0 0 2 3 (42535505476233) false = box22604_4_gram0_left := by decide +kernel

private def box22604_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram0_run0 0 0 2 3 (42535505476233) true).map Grid.toRows)
private def box22604_4_gram0_right : Option (Grid 12) := box22604_4_gram0_rightRows.map Grid.ofRows
private theorem box22604_4_gram0_right_eq : splitChild? row22604Orientation.signs box22604_4_gram0_run0 0 0 2 3 (42535505476233) true = box22604_4_gram0_right := by decide +kernel

private def box22604_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_4_gram1_run0 : Option (Grid 12) := box22604_4_gram1_run0Rows.map Grid.ofRows
private theorem box22604_4_gram1_run0_eq : (box22604_4_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_4_gram1_run0 := by decide +kernel

private theorem box22604_4_gram1_run : box22604_4_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_4_gram1_run0 :=
  box22604_4_gram1_run0_eq

private def box22604_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram1_run0 0 0 0 9 (41833981759355) false).map Grid.toRows)
private def box22604_4_gram1_left : Option (Grid 12) := box22604_4_gram1_leftRows.map Grid.ofRows
private theorem box22604_4_gram1_left_eq : splitChild? row22604Orientation.signs box22604_4_gram1_run0 0 0 0 9 (41833981759355) false = box22604_4_gram1_left := by decide +kernel

private def box22604_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram1_run0 0 0 0 9 (41833981759355) true).map Grid.toRows)
private def box22604_4_gram1_right : Option (Grid 12) := box22604_4_gram1_rightRows.map Grid.ofRows
private theorem box22604_4_gram1_right_eq : splitChild? row22604Orientation.signs box22604_4_gram1_run0 0 0 0 9 (41833981759355) true = box22604_4_gram1_right := by decide +kernel

private def box22604_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490))).map Grid.toRows)
private def box22604_4_gram2_run0 : Option (Grid 12) := box22604_4_gram2_run0Rows.map Grid.ofRows
private theorem box22604_4_gram2_run0_eq : (box22604_4_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490)) = box22604_4_gram2_run0 := by decide +kernel

private theorem box22604_4_gram2_run : box22604_4_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490) = box22604_4_gram2_run0 :=
  box22604_4_gram2_run0_eq

private def box22604_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram2_run0 0 0 2 3 (30220222702071) false).map Grid.toRows)
private def box22604_4_gram2_left : Option (Grid 12) := box22604_4_gram2_leftRows.map Grid.ofRows
private theorem box22604_4_gram2_left_eq : splitChild? row22604Orientation.signs box22604_4_gram2_run0 0 0 2 3 (30220222702071) false = box22604_4_gram2_left := by decide +kernel

private def box22604_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram2_run0 0 0 2 3 (30220222702071) true).map Grid.toRows)
private def box22604_4_gram2_right : Option (Grid 12) := box22604_4_gram2_rightRows.map Grid.ofRows
private theorem box22604_4_gram2_right_eq : splitChild? row22604Orientation.signs box22604_4_gram2_run0 0 0 2 3 (30220222702071) true = box22604_4_gram2_right := by decide +kernel

private def box22604_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram2_left.bind (run row22604Orientation.signs 6 0x615221536352803250212130))).map Grid.toRows)
private def box22604_4_gram3_run0 : Option (Grid 12) := box22604_4_gram3_run0Rows.map Grid.ofRows
private theorem box22604_4_gram3_run0_eq : (box22604_4_gram2_left.bind (run row22604Orientation.signs 6 0x615221536352803250212130)) = box22604_4_gram3_run0 := by decide +kernel

private theorem box22604_4_gram3_run : box22604_4_gram2_left.bind (run row22604Orientation.signs 6 0x615221536352803250212130) = box22604_4_gram3_run0 :=
  box22604_4_gram3_run0_eq

private def box22604_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram3_run0 0 0 0 9 (29869460843632) false).map Grid.toRows)
private def box22604_4_gram3_left : Option (Grid 12) := box22604_4_gram3_leftRows.map Grid.ofRows
private theorem box22604_4_gram3_left_eq : splitChild? row22604Orientation.signs box22604_4_gram3_run0 0 0 0 9 (29869460843632) false = box22604_4_gram3_left := by decide +kernel

private def box22604_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram3_run0 0 0 0 9 (29869460843632) true).map Grid.toRows)
private def box22604_4_gram3_right : Option (Grid 12) := box22604_4_gram3_rightRows.map Grid.ofRows
private theorem box22604_4_gram3_right_eq : splitChild? row22604Orientation.signs box22604_4_gram3_run0 0 0 0 9 (29869460843632) true = box22604_4_gram3_right := by decide +kernel

private def box22604_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram3_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b287829680967364716492834362764287324231403187216490439098604260983082968096716492834362764281328032423140314260983073209510829680967094976473649283986395624362423164906390439061909160983092309130))).map Grid.toRows)
private def box22604_4_gram4_run0 : Option (Grid 12) := box22604_4_gram4_run0Rows.map Grid.ofRows
private theorem box22604_4_gram4_run0_eq : (box22604_4_gram3_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b287829680967364716492834362764287324231403187216490439098604260983082968096716492834362764281328032423140314260983073209510829680967094976473649283986395624362423164906390439061909160983092309130)) = box22604_4_gram4_run0 := by decide +kernel

private def box22604_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram4_run0.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b2878296809673647164928343627642873242314031872164904390986042609830))).map Grid.toRows)
private def box22604_4_gram4_run32 : Option (Grid 12) := box22604_4_gram4_run32Rows.map Grid.ofRows
private theorem box22604_4_gram4_run32_eq : (box22604_4_gram4_run0.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b2878296809673647164928343627642873242314031872164904390986042609830)) = box22604_4_gram4_run32 := by decide +kernel

private def box22604_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram4_run32.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582))).map Grid.toRows)
private def box22604_4_gram4_run64 : Option (Grid 12) := box22604_4_gram4_run64Rows.map Grid.ofRows
private theorem box22604_4_gram4_run64_eq : (box22604_4_gram4_run32.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582)) = box22604_4_gram4_run64 := by decide +kernel

private def box22604_4_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram4_run64.bind (run row22604Orientation.signs 20 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b5328532753284328461732164904390))).map Grid.toRows)
private def box22604_4_gram4_run96 : Option (Grid 12) := box22604_4_gram4_run96Rows.map Grid.ofRows
private theorem box22604_4_gram4_run96_eq : (box22604_4_gram4_run64.bind (run row22604Orientation.signs 20 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b5328532753284328461732164904390)) = box22604_4_gram4_run96 := by decide +kernel

private theorem box22604_4_gram4_run : box22604_4_gram3_left.bind (run row22604Orientation.signs 116 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b287829680967364716492834362764287324231403187216490439098604260983082968096716492834362764281328032423140314260983073209510829680967094976473649283986395624362423164906390439061909160983092309130) = box22604_4_gram4_run96 :=
  run_from_eq row22604Orientation.signs 32 84 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b287829680967364716492834362764287324231403187216490439098604260983082968096716492834362764281328032423140314260983073209510829680967094976473649283986395624362423164906390439061909160983092309130 box22604_4_gram4_run0_eq (run_from_eq row22604Orientation.signs 32 52 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b2878296809673647164928343627642873242314031872164904390986042609830 box22604_4_gram4_run32_eq (run_from_eq row22604Orientation.signs 32 20 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582 box22604_4_gram4_run64_eq (box22604_4_gram4_run96_eq)))

def box22604_4_gram4 : Tree 12 := .close 116 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b532853275328432846173216490439042609830829680969586b4756175736471649283b573b2736582b3827642423140317321649054904390986042609830829695866175736471649283b2736582b38243627642853275328432813280324231403173216490439042609830b287829680967364716492834362764287324231403187216490439098604260983082968096716492834362764281328032423140314260983073209510829680967094976473649283986395624362423164906390439061909160983092309130
private theorem box22604_4_gram4_checked : box22604_4_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22604_4_gram4_run (by decide +kernel)

private def box22604_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram3_right.bind (run row22604Orientation.signs 31 0xb287719497642153403187216490439081329741534140314390719454719741403171946193956275324391913073207094976464906390439091609230))).map Grid.toRows)
private def box22604_4_gram5_run0 : Option (Grid 12) := box22604_4_gram5_run0Rows.map Grid.ofRows
private theorem box22604_4_gram5_run0_eq : (box22604_4_gram3_right.bind (run row22604Orientation.signs 31 0xb287719497642153403187216490439081329741534140314390719454719741403171946193956275324391913073207094976464906390439091609230)) = box22604_4_gram5_run0 := by decide +kernel

private theorem box22604_4_gram5_run : box22604_4_gram3_right.bind (run row22604Orientation.signs 31 0xb287719497642153403187216490439081329741534140314390719454719741403171946193956275324391913073207094976464906390439091609230) = box22604_4_gram5_run0 :=
  box22604_4_gram5_run0_eq

private def box22604_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram5_run0 0 0 2 3 (24062581314990) false).map Grid.toRows)
private def box22604_4_gram5_left : Option (Grid 12) := box22604_4_gram5_leftRows.map Grid.ofRows
private theorem box22604_4_gram5_left_eq : splitChild? row22604Orientation.signs box22604_4_gram5_run0 0 0 2 3 (24062581314990) false = box22604_4_gram5_left := by decide +kernel

private def box22604_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram5_run0 0 0 2 3 (24062581314990) true).map Grid.toRows)
private def box22604_4_gram5_right : Option (Grid 12) := box22604_4_gram5_rightRows.map Grid.ofRows
private theorem box22604_4_gram5_right_eq : splitChild? row22604Orientation.signs box22604_4_gram5_run0 0 0 2 3 (24062581314990) true = box22604_4_gram5_right := by decide +kernel

private def box22604_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram5_left.bind (run row22604Orientation.signs 11 0x54716352753281328032403187217321502143902130))).map Grid.toRows)
private def box22604_4_gram6_run0 : Option (Grid 12) := box22604_4_gram6_run0Rows.map Grid.ofRows
private theorem box22604_4_gram6_run0_eq : (box22604_4_gram5_left.bind (run row22604Orientation.signs 11 0x54716352753281328032403187217321502143902130)) = box22604_4_gram6_run0 := by decide +kernel

private theorem box22604_4_gram6_run : box22604_4_gram5_left.bind (run row22604Orientation.signs 11 0x54716352753281328032403187217321502143902130) = box22604_4_gram6_run0 :=
  box22604_4_gram6_run0_eq

private def box22604_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram6_run0 0 0 0 9 (35851721301493) false).map Grid.toRows)
private def box22604_4_gram6_left : Option (Grid 12) := box22604_4_gram6_leftRows.map Grid.ofRows
private theorem box22604_4_gram6_left_eq : splitChild? row22604Orientation.signs box22604_4_gram6_run0 0 0 0 9 (35851721301493) false = box22604_4_gram6_left := by decide +kernel

private def box22604_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram6_run0 0 0 0 9 (35851721301493) true).map Grid.toRows)
private def box22604_4_gram6_right : Option (Grid 12) := box22604_4_gram6_rightRows.map Grid.ofRows
private theorem box22604_4_gram6_right_eq : splitChild? row22604Orientation.signs box22604_4_gram6_run0 0 0 0 9 (35851721301493) true = box22604_4_gram6_right := by decide +kernel

private def box22604_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram6_left.bind (run row22604Orientation.signs 32 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b38275326571974187217621732164909830b287829671949764736480648193619398639562843287619741954154314231403176216490639043906190983092309130))).map Grid.toRows)
private def box22604_4_gram7_run0 : Option (Grid 12) := box22604_4_gram7_run0Rows.map Grid.ofRows
private theorem box22604_4_gram7_run0_eq : (box22604_4_gram6_left.bind (run row22604Orientation.signs 32 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b38275326571974187217621732164909830b287829671949764736480648193619398639562843287619741954154314231403176216490639043906190983092309130)) = box22604_4_gram7_run0 := by decide +kernel

private def box22604_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram7_run0.bind (run row22604Orientation.signs 21 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b3827532))).map Grid.toRows)
private def box22604_4_gram7_run32 : Option (Grid 12) := box22604_4_gram7_run32Rows.map Grid.ofRows
private theorem box22604_4_gram7_run32_eq : (box22604_4_gram7_run0.bind (run row22604Orientation.signs 21 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b3827532)) = box22604_4_gram7_run32 := by decide +kernel

private theorem box22604_4_gram7_run : box22604_4_gram6_left.bind (run row22604Orientation.signs 53 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b38275326571974187217621732164909830b287829671949764736480648193619398639562843287619741954154314231403176216490639043906190983092309130) = box22604_4_gram7_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b38275326571974187217621732164909830b287829671949764736480648193619398639562843287619741954154314231403176216490639043906190983092309130 box22604_4_gram7_run0_eq (box22604_4_gram7_run32_eq)

def box22604_4_gram7 : Tree 12 := .close 53 0x82a5a895a285a2b3b273b382a3628532732185a68296a386a876a795a265719497647364b273b38275326571974187217621732164909830b287829671949764736480648193619398639562843287619741954154314231403176216490639043906190983092309130
private theorem box22604_4_gram7_checked : box22604_4_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box22604_4_gram7_run (by decide +kernel)

private def box22604_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram6_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6a186a876a79571948432813280326571547187619741954154314231403176214390829671949764619398639562974192314031649063904390983092309130))).map Grid.toRows)
private def box22604_4_gram8_run0 : Option (Grid 12) := box22604_4_gram8_run0Rows.map Grid.ofRows
private theorem box22604_4_gram8_run0_eq : (box22604_4_gram6_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6a186a876a79571948432813280326571547187619741954154314231403176214390829671949764619398639562974192314031649063904390983092309130)) = box22604_4_gram8_run0 := by decide +kernel

private def box22604_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram8_run0.bind (run row22604Orientation.signs 26 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6))).map Grid.toRows)
private def box22604_4_gram8_run32 : Option (Grid 12) := box22604_4_gram8_run32Rows.map Grid.ofRows
private theorem box22604_4_gram8_run32_eq : (box22604_4_gram8_run0.bind (run row22604Orientation.signs 26 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6)) = box22604_4_gram8_run32 := by decide +kernel

private theorem box22604_4_gram8_run : box22604_4_gram6_right.bind (run row22604Orientation.signs 58 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6a186a876a79571948432813280326571547187619741954154314231403176214390829671949764619398639562974192314031649063904390983092309130) = box22604_4_gram8_run32 :=
  run_from_eq row22604Orientation.signs 32 26 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6a186a876a79571948432813280326571547187619741954154314231403176214390829671949764619398639562974192314031649063904390983092309130 box22604_4_gram8_run0_eq (box22604_4_gram8_run32_eq)

def box22604_4_gram8 : Tree 12 := .close 58 0x85bab5a9a986958698a5a895b974b983b573b3828532b432a8408296a095b273b382a051974195417341534143909830b28785a6a186a876a79571948432813280326571547187619741954154314231403176214390829671949764619398639562974192314031649063904390983092309130
private theorem box22604_4_gram8_checked : box22604_4_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram8_run (by decide +kernel)

def box22604_4_gram6 : Tree 12 := .split 11 0x54716352753281328032403187217321502143902130 0 9 (35851721301493) box22604_4_gram7 box22604_4_gram8
private theorem box22604_4_gram6_checked : box22604_4_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram6_run box22604_4_gram6_left_eq box22604_4_gram6_right_eq box22604_4_gram7_checked box22604_4_gram8_checked

private def box22604_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram5_right.bind (run row22604Orientation.signs 32 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186a876a795a0956193b273986397532153b38295626352604298327532843281326132803265718261325195319231423187217621732153215021439042602130))).map Grid.toRows)
private def box22604_4_gram9_run0 : Option (Grid 12) := box22604_4_gram9_run0Rows.map Grid.ofRows
private theorem box22604_4_gram9_run0_eq : (box22604_4_gram5_right.bind (run row22604Orientation.signs 32 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186a876a795a0956193b273986397532153b38295626352604298327532843281326132803265718261325195319231423187217621732153215021439042602130)) = box22604_4_gram9_run0 := by decide +kernel

private def box22604_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram9_run0.bind (run row22604Orientation.signs 19 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186))).map Grid.toRows)
private def box22604_4_gram9_run32 : Option (Grid 12) := box22604_4_gram9_run32Rows.map Grid.ofRows
private theorem box22604_4_gram9_run32_eq : (box22604_4_gram9_run0.bind (run row22604Orientation.signs 19 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186)) = box22604_4_gram9_run32 := by decide +kernel

private theorem box22604_4_gram9_run : box22604_4_gram5_right.bind (run row22604Orientation.signs 51 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186a876a795a0956193b273986397532153b38295626352604298327532843281326132803265718261325195319231423187217621732153215021439042602130) = box22604_4_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 19 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186a876a795a0956193b273986397532153b38295626352604298327532843281326132803265718261325195319231423187217621732153215021439042602130 box22604_4_gram9_run0_eq (box22604_4_gram9_run32_eq)

def box22604_4_gram9 : Tree 12 := .close 51 0xb2a3b273a253b382a382b372a351a251325173215321a360a160a840213061208296a386a186a876a795a0956193b273986397532153b38295626352604298327532843281326132803265718261325195319231423187217621732153215021439042602130
private theorem box22604_4_gram9_checked : box22604_4_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram9_run (by decide +kernel)

def box22604_4_gram5 : Tree 12 := .split 31 0xb287719497642153403187216490439081329741534140314390719454719741403171946193956275324391913073207094976464906390439091609230 2 3 (24062581314990) box22604_4_gram6 box22604_4_gram9
private theorem box22604_4_gram5_checked : box22604_4_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_4_gram5_run box22604_4_gram5_left_eq box22604_4_gram5_right_eq box22604_4_gram6_checked box22604_4_gram9_checked

def box22604_4_gram3 : Tree 12 := .split 6 0x615221536352803250212130 0 9 (29869460843632) box22604_4_gram4 box22604_4_gram5
private theorem box22604_4_gram3_checked : box22604_4_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram3_run box22604_4_gram3_left_eq box22604_4_gram3_right_eq box22604_4_gram4_checked box22604_4_gram5_checked

private def box22604_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_4_gram10_run0 : Option (Grid 12) := box22604_4_gram10_run0Rows.map Grid.ofRows
private theorem box22604_4_gram10_run0_eq : (box22604_4_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_4_gram10_run0 := by decide +kernel

private theorem box22604_4_gram10_run : box22604_4_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_4_gram10_run0 :=
  box22604_4_gram10_run0_eq

def box22604_4_gram10 : Tree 12 := .close 2 0x50212130
private theorem box22604_4_gram10_checked : box22604_4_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram10_run (by decide +kernel)

def box22604_4_gram2 : Tree 12 := .split 5 0x65405471849661746490 2 3 (30220222702071) box22604_4_gram3 box22604_4_gram10
private theorem box22604_4_gram2_checked : box22604_4_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram2_run box22604_4_gram2_left_eq box22604_4_gram2_right_eq box22604_4_gram3_checked box22604_4_gram10_checked

private def box22604_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130849697649140))).map Grid.toRows)
private def box22604_4_gram11_run0 : Option (Grid 12) := box22604_4_gram11_run0Rows.map Grid.ofRows
private theorem box22604_4_gram11_run0_eq : (box22604_4_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130849697649140)) = box22604_4_gram11_run0 := by decide +kernel

private theorem box22604_4_gram11_run : box22604_4_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130849697649140) = box22604_4_gram11_run0 :=
  box22604_4_gram11_run0_eq

private def box22604_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram11_run0 0 0 2 3 (30220222702071) false).map Grid.toRows)
private def box22604_4_gram11_left : Option (Grid 12) := box22604_4_gram11_leftRows.map Grid.ofRows
private theorem box22604_4_gram11_left_eq : splitChild? row22604Orientation.signs box22604_4_gram11_run0 0 0 2 3 (30220222702071) false = box22604_4_gram11_left := by decide +kernel

private def box22604_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram11_run0 0 0 2 3 (30220222702071) true).map Grid.toRows)
private def box22604_4_gram11_right : Option (Grid 12) := box22604_4_gram11_rightRows.map Grid.ofRows
private theorem box22604_4_gram11_right_eq : splitChild? row22604Orientation.signs box22604_4_gram11_run0 0 0 2 3 (30220222702071) true = box22604_4_gram11_right := by decide +kernel

private def box22604_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram11_left.bind (run row22604Orientation.signs 2 0x75327341))).map Grid.toRows)
private def box22604_4_gram12_run0 : Option (Grid 12) := box22604_4_gram12_run0Rows.map Grid.ofRows
private theorem box22604_4_gram12_run0_eq : (box22604_4_gram11_left.bind (run row22604Orientation.signs 2 0x75327341)) = box22604_4_gram12_run0 := by decide +kernel

private theorem box22604_4_gram12_run : box22604_4_gram11_left.bind (run row22604Orientation.signs 2 0x75327341) = box22604_4_gram12_run0 :=
  box22604_4_gram12_run0_eq

private def box22604_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram12_run0 0 0 0 9 (53798502675078) false).map Grid.toRows)
private def box22604_4_gram12_left : Option (Grid 12) := box22604_4_gram12_leftRows.map Grid.ofRows
private theorem box22604_4_gram12_left_eq : splitChild? row22604Orientation.signs box22604_4_gram12_run0 0 0 0 9 (53798502675078) false = box22604_4_gram12_left := by decide +kernel

private def box22604_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram12_run0 0 0 0 9 (53798502675078) true).map Grid.toRows)
private def box22604_4_gram12_right : Option (Grid 12) := box22604_4_gram12_rightRows.map Grid.ofRows
private theorem box22604_4_gram12_right_eq : splitChild? row22604Orientation.signs box22604_4_gram12_run0 0 0 0 9 (53798502675078) true = box22604_4_gram12_right := by decide +kernel

private def box22604_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram12_left.bind (run row22604Orientation.signs 28 0x7194215397419541534140314390719454719741719497414031439071946174976497414031649043907194976440316490439061909130))).map Grid.toRows)
private def box22604_4_gram13_run0 : Option (Grid 12) := box22604_4_gram13_run0Rows.map Grid.ofRows
private theorem box22604_4_gram13_run0_eq : (box22604_4_gram12_left.bind (run row22604Orientation.signs 28 0x7194215397419541534140314390719454719741719497414031439071946174976497414031649043907194976440316490439061909130)) = box22604_4_gram13_run0 := by decide +kernel

private theorem box22604_4_gram13_run : box22604_4_gram12_left.bind (run row22604Orientation.signs 28 0x7194215397419541534140314390719454719741719497414031439071946174976497414031649043907194976440316490439061909130) = box22604_4_gram13_run0 :=
  box22604_4_gram13_run0_eq

private def box22604_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram13_run0 0 0 2 3 (24062581314990) false).map Grid.toRows)
private def box22604_4_gram13_left : Option (Grid 12) := box22604_4_gram13_leftRows.map Grid.ofRows
private theorem box22604_4_gram13_left_eq : splitChild? row22604Orientation.signs box22604_4_gram13_run0 0 0 2 3 (24062581314990) false = box22604_4_gram13_left := by decide +kernel

private def box22604_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram13_run0 0 0 2 3 (24062581314990) true).map Grid.toRows)
private def box22604_4_gram13_right : Option (Grid 12) := box22604_4_gram13_rightRows.map Grid.ofRows
private theorem box22604_4_gram13_right_eq : splitChild? row22604Orientation.signs box22604_4_gram13_run0 0 0 2 3 (24062581314990) true = box22604_4_gram13_right := by decide +kernel

private def box22604_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram13_left.bind (run row22604Orientation.signs 29 0xa362a275b382b287a795873295417341543140314390954040314390403143906352853275328032547197414031872173215021439065402130))).map Grid.toRows)
private def box22604_4_gram14_run0 : Option (Grid 12) := box22604_4_gram14_run0Rows.map Grid.ofRows
private theorem box22604_4_gram14_run0_eq : (box22604_4_gram13_left.bind (run row22604Orientation.signs 29 0xa362a275b382b287a795873295417341543140314390954040314390403143906352853275328032547197414031872173215021439065402130)) = box22604_4_gram14_run0 := by decide +kernel

private theorem box22604_4_gram14_run : box22604_4_gram13_left.bind (run row22604Orientation.signs 29 0xa362a275b382b287a795873295417341543140314390954040314390403143906352853275328032547197414031872173215021439065402130) = box22604_4_gram14_run0 :=
  box22604_4_gram14_run0_eq

private def box22604_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram14_run0 0 0 0 9 (47816242217216) false).map Grid.toRows)
private def box22604_4_gram14_left : Option (Grid 12) := box22604_4_gram14_leftRows.map Grid.ofRows
private theorem box22604_4_gram14_left_eq : splitChild? row22604Orientation.signs box22604_4_gram14_run0 0 0 0 9 (47816242217216) false = box22604_4_gram14_left := by decide +kernel

private def box22604_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram14_run0 0 0 0 9 (47816242217216) true).map Grid.toRows)
private def box22604_4_gram14_right : Option (Grid 12) := box22604_4_gram14_rightRows.map Grid.ofRows
private theorem box22604_4_gram14_right_eq : splitChild? row22604Orientation.signs box22604_4_gram14_run0 0 0 0 9 (47816242217216) true = box22604_4_gram14_right := by decide +kernel

private def box22604_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram14_left.bind (run row22604Orientation.signs 25 0x853285a6829698a5a890654085a6a095a864a0528432954154314231a4904390a296a0959863403164906390439092309130))).map Grid.toRows)
private def box22604_4_gram15_run0 : Option (Grid 12) := box22604_4_gram15_run0Rows.map Grid.ofRows
private theorem box22604_4_gram15_run0_eq : (box22604_4_gram14_left.bind (run row22604Orientation.signs 25 0x853285a6829698a5a890654085a6a095a864a0528432954154314231a4904390a296a0959863403164906390439092309130)) = box22604_4_gram15_run0 := by decide +kernel

private theorem box22604_4_gram15_run : box22604_4_gram14_left.bind (run row22604Orientation.signs 25 0x853285a6829698a5a890654085a6a095a864a0528432954154314231a4904390a296a0959863403164906390439092309130) = box22604_4_gram15_run0 :=
  box22604_4_gram15_run0_eq

def box22604_4_gram15 : Tree 12 := .close 25 0x853285a6829698a5a890654085a6a095a864a0528432954154314231a4904390a296a0959863403164906390439092309130
private theorem box22604_4_gram15_checked : box22604_4_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box22604_4_gram15_run (by decide +kernel)

private def box22604_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram14_right.bind (run row22604Orientation.signs 32 0x62a5a285a275a283a890654085b7a386a795a395a095a352a052873297417341b5a9a2967194b974b983b532b432974195415431423140314390983092309130))).map Grid.toRows)
private def box22604_4_gram16_run0 : Option (Grid 12) := box22604_4_gram16_run0Rows.map Grid.ofRows
private theorem box22604_4_gram16_run0_eq : (box22604_4_gram14_right.bind (run row22604Orientation.signs 32 0x62a5a285a275a283a890654085b7a386a795a395a095a352a052873297417341b5a9a2967194b974b983b532b432974195415431423140314390983092309130)) = box22604_4_gram16_run0 := by decide +kernel

private theorem box22604_4_gram16_run : box22604_4_gram14_right.bind (run row22604Orientation.signs 32 0x62a5a285a275a283a890654085b7a386a795a395a095a352a052873297417341b5a9a2967194b974b983b532b432974195415431423140314390983092309130) = box22604_4_gram16_run0 :=
  box22604_4_gram16_run0_eq

def box22604_4_gram16 : Tree 12 := .close 32 0x62a5a285a275a283a890654085b7a386a795a395a095a352a052873297417341b5a9a2967194b974b983b532b432974195415431423140314390983092309130
private theorem box22604_4_gram16_checked : box22604_4_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram16_run (by decide +kernel)

def box22604_4_gram14 : Tree 12 := .split 29 0xa362a275b382b287a795873295417341543140314390954040314390403143906352853275328032547197414031872173215021439065402130 0 9 (47816242217216) box22604_4_gram15 box22604_4_gram16
private theorem box22604_4_gram14_checked : box22604_4_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram14_run box22604_4_gram14_left_eq box22604_4_gram14_right_eq box22604_4_gram15_checked box22604_4_gram16_checked

private def box22604_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram13_right.bind (run row22604Orientation.signs 28 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a0956352753280323251953192318721762173215321502165402130))).map Grid.toRows)
private def box22604_4_gram17_run0 : Option (Grid 12) := box22604_4_gram17_run0Rows.map Grid.ofRows
private theorem box22604_4_gram17_run0_eq : (box22604_4_gram13_right.bind (run row22604Orientation.signs 28 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a0956352753280323251953192318721762173215321502165402130)) = box22604_4_gram17_run0 := by decide +kernel

private theorem box22604_4_gram17_run : box22604_4_gram13_right.bind (run row22604Orientation.signs 28 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a0956352753280323251953192318721762173215321502165402130) = box22604_4_gram17_run0 :=
  box22604_4_gram17_run0_eq

def box22604_4_gram17 : Tree 12 := .close 28 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a0956352753280323251953192318721762173215321502165402130
private theorem box22604_4_gram17_checked : box22604_4_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram17_run (by decide +kernel)

def box22604_4_gram13 : Tree 12 := .split 28 0x7194215397419541534140314390719454719741719497414031439071946174976497414031649043907194976440316490439061909130 2 3 (24062581314990) box22604_4_gram14 box22604_4_gram17
private theorem box22604_4_gram13_checked : box22604_4_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram13_run box22604_4_gram13_left_eq box22604_4_gram13_right_eq box22604_4_gram14_checked box22604_4_gram17_checked

private def box22604_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram12_right.bind (run row22604Orientation.signs 32 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a095719497535471435197419541534154315031403143907395719497535471974195415341543140314390739571949753435197419541534154315471403143907395719497539741953140317395719497534351974195415341547173415431a29671944391974192309130))).map Grid.toRows)
private def box22604_4_gram18_run0 : Option (Grid 12) := box22604_4_gram18_run0Rows.map Grid.ofRows
private theorem box22604_4_gram18_run0_eq : (box22604_4_gram12_right.bind (run row22604Orientation.signs 32 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a095719497535471435197419541534154315031403143907395719497535471974195415341543140314390739571949753435197419541534154315471403143907395719497539741953140317395719497534351974195415341547173415431a29671944391974192309130)) = box22604_4_gram18_run0 := by decide +kernel

private def box22604_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram18_run0.bind (run row22604Orientation.signs 32 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a0957194975354714351974195415341543150314031439073957194975354719741954153415431403143907395))).map Grid.toRows)
private def box22604_4_gram18_run32 : Option (Grid 12) := box22604_4_gram18_run32Rows.map Grid.ofRows
private theorem box22604_4_gram18_run32_eq : (box22604_4_gram18_run0.bind (run row22604Orientation.signs 32 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a0957194975354714351974195415341543150314031439073957194975354719741954153415431403143907395)) = box22604_4_gram18_run32 := by decide +kernel

private def box22604_4_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram18_run32.bind (run row22604Orientation.signs 31 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153))).map Grid.toRows)
private def box22604_4_gram18_run64 : Option (Grid 12) := box22604_4_gram18_run64Rows.map Grid.ofRows
private theorem box22604_4_gram18_run64_eq : (box22604_4_gram18_run32.bind (run row22604Orientation.signs 31 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153)) = box22604_4_gram18_run64 := by decide +kernel

private theorem box22604_4_gram18_run : box22604_4_gram12_right.bind (run row22604Orientation.signs 95 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a095719497535471435197419541534154315031403143907395719497535471974195415341543140314390739571949753435197419541534154315471403143907395719497539741953140317395719497534351974195415341547173415431a29671944391974192309130) = box22604_4_gram18_run64 :=
  run_from_eq row22604Orientation.signs 32 63 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a095719497535471435197419541534154315031403143907395719497535471974195415341543140314390739571949753435197419541534154315471403143907395719497539741953140317395719497534351974195415341547173415431a29671944391974192309130 box22604_4_gram18_run0_eq (run_from_eq row22604Orientation.signs 32 31 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a0957194975354714351974195415341543150314031439073957194975354719741954153415431403143907395 box22604_4_gram18_run32_eq (box22604_4_gram18_run64_eq))

private def box22604_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram18_run64 0 0 2 3 (24062581314990) false).map Grid.toRows)
private def box22604_4_gram18_left : Option (Grid 12) := box22604_4_gram18_leftRows.map Grid.ofRows
private theorem box22604_4_gram18_left_eq : splitChild? row22604Orientation.signs box22604_4_gram18_run64 0 0 2 3 (24062581314990) false = box22604_4_gram18_left := by decide +kernel

private def box22604_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_4_gram18_run64 0 0 2 3 (24062581314990) true).map Grid.toRows)
private def box22604_4_gram18_right : Option (Grid 12) := box22604_4_gram18_rightRows.map Grid.ofRows
private theorem box22604_4_gram18_right_eq : splitChild? row22604Orientation.signs box22604_4_gram18_run64 0 0 2 3 (24062581314990) true = box22604_4_gram18_right := by decide +kernel

private def box22604_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram18_left.bind (run row22604Orientation.signs 29 0x95a885a6a98698a5a895a893a892a35285bab5a9a296a386a275b974b983a892a36263529832b53285327532b432923142317321654092302130))).map Grid.toRows)
private def box22604_4_gram19_run0 : Option (Grid 12) := box22604_4_gram19_run0Rows.map Grid.ofRows
private theorem box22604_4_gram19_run0_eq : (box22604_4_gram18_left.bind (run row22604Orientation.signs 29 0x95a885a6a98698a5a895a893a892a35285bab5a9a296a386a275b974b983a892a36263529832b53285327532b432923142317321654092302130)) = box22604_4_gram19_run0 := by decide +kernel

private theorem box22604_4_gram19_run : box22604_4_gram18_left.bind (run row22604Orientation.signs 29 0x95a885a6a98698a5a895a893a892a35285bab5a9a296a386a275b974b983a892a36263529832b53285327532b432923142317321654092302130) = box22604_4_gram19_run0 :=
  box22604_4_gram19_run0_eq

def box22604_4_gram19 : Tree 12 := .close 29 0x95a885a6a98698a5a895a893a892a35285bab5a9a296a386a275b974b983a892a36263529832b53285327532b432923142317321654092302130
private theorem box22604_4_gram19_checked : box22604_4_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box22604_4_gram19_run (by decide +kernel)

private def box22604_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram18_right.bind (run row22604Orientation.signs 32 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a98296a495a395a295a095b975b974a35497532153a36263529832b5327532b432843281328032325140519741953192314231732153215021a490439065402130))).map Grid.toRows)
private def box22604_4_gram20_run0 : Option (Grid 12) := box22604_4_gram20_run0Rows.map Grid.ofRows
private theorem box22604_4_gram20_run0_eq : (box22604_4_gram18_right.bind (run row22604Orientation.signs 32 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a98296a495a395a295a095b975b974a35497532153a36263529832b5327532b432843281328032325140519741953192314231732153215021a490439065402130)) = box22604_4_gram20_run0 := by decide +kernel

private def box22604_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram20_run0.bind (run row22604Orientation.signs 20 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a9))).map Grid.toRows)
private def box22604_4_gram20_run32 : Option (Grid 12) := box22604_4_gram20_run32Rows.map Grid.ofRows
private theorem box22604_4_gram20_run32_eq : (box22604_4_gram20_run0.bind (run row22604Orientation.signs 20 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a9)) = box22604_4_gram20_run32 := by decide +kernel

private theorem box22604_4_gram20_run : box22604_4_gram18_right.bind (run row22604Orientation.signs 52 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a98296a495a395a295a095b975b974a35497532153a36263529832b5327532b432843281328032325140519741953192314231732153215021a490439065402130) = box22604_4_gram20_run32 :=
  run_from_eq row22604Orientation.signs 32 20 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a98296a495a395a295a095b975b974a35497532153a36263529832b5327532b432843281328032325140519741953192314231732153215021a490439065402130 box22604_4_gram20_run0_eq (box22604_4_gram20_run32_eq)

def box22604_4_gram20 : Tree 12 := .close 52 0xa083a05380538043a3828532a251325153218021502184a0a490a190a180a860a840213085bab5a98296a495a395a295a095b975b974a35497532153a36263529832b5327532b432843281328032325140519741953192314231732153215021a490439065402130
private theorem box22604_4_gram20_checked : box22604_4_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram20_run (by decide +kernel)

def box22604_4_gram18 : Tree 12 := .split 95 0xb287a275719497532153b3828732435195415341543140314390b2877395a0528732547143519741954153415431403187214390a7957395719497532153547143519741954153415431403143907395a095719497535471435197419541534154315031403143907395719497535471974195415341543140314390739571949753435197419541534154315471403143907395719497539741953140317395719497534351974195415341547173415431a29671944391974192309130 2 3 (24062581314990) box22604_4_gram19 box22604_4_gram20
private theorem box22604_4_gram18_checked : box22604_4_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box22604_4_gram18_run box22604_4_gram18_left_eq box22604_4_gram18_right_eq box22604_4_gram19_checked box22604_4_gram20_checked

def box22604_4_gram12 : Tree 12 := .split 2 0x75327341 0 9 (53798502675078) box22604_4_gram13 box22604_4_gram18
private theorem box22604_4_gram12_checked : box22604_4_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram12_run box22604_4_gram12_left_eq box22604_4_gram12_right_eq box22604_4_gram13_checked box22604_4_gram18_checked

private def box22604_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram11_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_4_gram21_run0 : Option (Grid 12) := box22604_4_gram21_run0Rows.map Grid.ofRows
private theorem box22604_4_gram21_run0_eq : (box22604_4_gram11_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_4_gram21_run0 := by decide +kernel

private theorem box22604_4_gram21_run : box22604_4_gram11_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_4_gram21_run0 :=
  box22604_4_gram21_run0_eq

def box22604_4_gram21 : Tree 12 := .close 2 0x50212130
private theorem box22604_4_gram21_checked : box22604_4_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram21_run (by decide +kernel)

def box22604_4_gram11 : Tree 12 := .split 6 0x719443919130849697649140 2 3 (30220222702071) box22604_4_gram12 box22604_4_gram21
private theorem box22604_4_gram11_checked : box22604_4_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_4_gram11_run box22604_4_gram11_left_eq box22604_4_gram11_right_eq box22604_4_gram12_checked box22604_4_gram21_checked

def box22604_4_gram1 : Tree 12 := .split 2 0x50212130 0 9 (41833981759355) box22604_4_gram2 box22604_4_gram11
private theorem box22604_4_gram1_checked : box22604_4_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_4_gram1_run box22604_4_gram1_left_eq box22604_4_gram1_right_eq box22604_4_gram2_checked box22604_4_gram11_checked

private def box22604_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_4_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_4_gram22_run0 : Option (Grid 12) := box22604_4_gram22_run0Rows.map Grid.ofRows
private theorem box22604_4_gram22_run0_eq : (box22604_4_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_4_gram22_run0 := by decide +kernel

private theorem box22604_4_gram22_run : box22604_4_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_4_gram22_run0 :=
  box22604_4_gram22_run0_eq

def box22604_4_gram22 : Tree 12 := .close 1 0x3120
private theorem box22604_4_gram22_checked : box22604_4_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_4_gram22_run (by decide +kernel)

def box22604_4_gram0 : Tree 12 := .split 10 0x715421533210a496215373518531649032802130 2 3 (42535505476233) box22604_4_gram1 box22604_4_gram22
private theorem box22604_4_gram0_checked : box22604_4_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_4_start = true :=
  Tree.checkToFrom_split_eq box22604_4_gram0_run box22604_4_gram0_left_eq box22604_4_gram0_right_eq box22604_4_gram1_checked box22604_4_gram22_checked

def box22604_4 : CoherenceTree 12 := .box box22604_4_gram0

theorem box22604_4_checked : box22604_4.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22604_4_gram0)
    box22604_4_start_eq box22604_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
