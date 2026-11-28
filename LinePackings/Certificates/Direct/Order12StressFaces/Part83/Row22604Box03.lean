module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box22604_3_start : Option (Grid 12) := box22604_3_startRows.map Grid.ofRows
private theorem box22604_3_start_eq : (some (angleStart row22604Pattern row22604Cuts (204896190859312, 205265626766245))) = box22604_3_start := by decide +kernel

private def box22604_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_start.bind (run row22604Orientation.signs 10 0x21533210a4967154215373518531649032802130))).map Grid.toRows)
private def box22604_3_gram0_run0 : Option (Grid 12) := box22604_3_gram0_run0Rows.map Grid.ofRows
private theorem box22604_3_gram0_run0_eq : (box22604_3_start.bind (run row22604Orientation.signs 10 0x21533210a4967154215373518531649032802130)) = box22604_3_gram0_run0 := by decide +kernel

private theorem box22604_3_gram0_run : box22604_3_start.bind (run row22604Orientation.signs 10 0x21533210a4967154215373518531649032802130) = box22604_3_gram0_run0 :=
  box22604_3_gram0_run0_eq

private def box22604_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram0_run0 0 0 2 3 (41358665541235) false).map Grid.toRows)
private def box22604_3_gram0_left : Option (Grid 12) := box22604_3_gram0_leftRows.map Grid.ofRows
private theorem box22604_3_gram0_left_eq : splitChild? row22604Orientation.signs box22604_3_gram0_run0 0 0 2 3 (41358665541235) false = box22604_3_gram0_left := by decide +kernel

private def box22604_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram0_run0 0 0 2 3 (41358665541235) true).map Grid.toRows)
private def box22604_3_gram0_right : Option (Grid 12) := box22604_3_gram0_rightRows.map Grid.ofRows
private theorem box22604_3_gram0_right_eq : splitChild? row22604Orientation.signs box22604_3_gram0_run0 0 0 2 3 (41358665541235) true = box22604_3_gram0_right := by decide +kernel

private def box22604_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_3_gram1_run0 : Option (Grid 12) := box22604_3_gram1_run0Rows.map Grid.ofRows
private theorem box22604_3_gram1_run0_eq : (box22604_3_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_3_gram1_run0 := by decide +kernel

private theorem box22604_3_gram1_run : box22604_3_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_3_gram1_run0 :=
  box22604_3_gram1_run0_eq

private def box22604_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram1_run0 0 0 0 9 (40803674229393) false).map Grid.toRows)
private def box22604_3_gram1_left : Option (Grid 12) := box22604_3_gram1_leftRows.map Grid.ofRows
private theorem box22604_3_gram1_left_eq : splitChild? row22604Orientation.signs box22604_3_gram1_run0 0 0 0 9 (40803674229393) false = box22604_3_gram1_left := by decide +kernel

private def box22604_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram1_run0 0 0 0 9 (40803674229393) true).map Grid.toRows)
private def box22604_3_gram1_right : Option (Grid 12) := box22604_3_gram1_rightRows.map Grid.ofRows
private theorem box22604_3_gram1_right_eq : splitChild? row22604Orientation.signs box22604_3_gram1_run0 0 0 0 9 (40803674229393) true = box22604_3_gram1_right := by decide +kernel

private def box22604_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490))).map Grid.toRows)
private def box22604_3_gram2_run0 : Option (Grid 12) := box22604_3_gram2_run0Rows.map Grid.ofRows
private theorem box22604_3_gram2_run0_eq : (box22604_3_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490)) = box22604_3_gram2_run0 := by decide +kernel

private theorem box22604_3_gram2_run : box22604_3_gram1_left.bind (run row22604Orientation.signs 5 0x65405471849661746490) = box22604_3_gram2_run0 :=
  box22604_3_gram2_run0_eq

private def box22604_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram2_run0 0 0 2 3 (29093465348938) false).map Grid.toRows)
private def box22604_3_gram2_left : Option (Grid 12) := box22604_3_gram2_leftRows.map Grid.ofRows
private theorem box22604_3_gram2_left_eq : splitChild? row22604Orientation.signs box22604_3_gram2_run0 0 0 2 3 (29093465348938) false = box22604_3_gram2_left := by decide +kernel

private def box22604_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram2_run0 0 0 2 3 (29093465348938) true).map Grid.toRows)
private def box22604_3_gram2_right : Option (Grid 12) := box22604_3_gram2_rightRows.map Grid.ofRows
private theorem box22604_3_gram2_right_eq : splitChild? row22604Orientation.signs box22604_3_gram2_run0 0 0 2 3 (29093465348938) true = box22604_3_gram2_right := by decide +kernel

private def box22604_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram2_left.bind (run row22604Orientation.signs 5 0x91606132635280322130))).map Grid.toRows)
private def box22604_3_gram3_run0 : Option (Grid 12) := box22604_3_gram3_run0Rows.map Grid.ofRows
private theorem box22604_3_gram3_run0_eq : (box22604_3_gram2_left.bind (run row22604Orientation.signs 5 0x91606132635280322130)) = box22604_3_gram3_run0 := by decide +kernel

private theorem box22604_3_gram3_run : box22604_3_gram2_left.bind (run row22604Orientation.signs 5 0x91606132635280322130) = box22604_3_gram3_run0 :=
  box22604_3_gram3_run0_eq

private def box22604_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram3_run0 0 0 0 9 (28815969693017) false).map Grid.toRows)
private def box22604_3_gram3_left : Option (Grid 12) := box22604_3_gram3_leftRows.map Grid.ofRows
private theorem box22604_3_gram3_left_eq : splitChild? row22604Orientation.signs box22604_3_gram3_run0 0 0 0 9 (28815969693017) false = box22604_3_gram3_left := by decide +kernel

private def box22604_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram3_run0 0 0 0 9 (28815969693017) true).map Grid.toRows)
private def box22604_3_gram3_right : Option (Grid 12) := box22604_3_gram3_rightRows.map Grid.ofRows
private theorem box22604_3_gram3_right_eq : splitChild? row22604Orientation.signs box22604_3_gram3_run0 0 0 0 9 (28815969693017) true = box22604_3_gram3_right := by decide +kernel

private def box22604_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram3_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a682968096716492839562436276428732853275328432813242314031732142609830732095106510a89682968096b47570949764736471649283986395624362764242316490639043906190983092309130))).map Grid.toRows)
private def box22604_3_gram4_run0 : Option (Grid 12) := box22604_3_gram4_run0Rows.map Grid.ofRows
private theorem box22604_3_gram4_run0_eq : (box22604_3_gram3_left.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a682968096716492839562436276428732853275328432813242314031732142609830732095106510a89682968096b47570949764736471649283986395624362764242316490639043906190983092309130)) = box22604_3_gram4_run0 := by decide +kernel

private def box22604_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram4_run0.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a6829680967164928395624362764287328532))).map Grid.toRows)
private def box22604_3_gram4_run32 : Option (Grid 12) := box22604_3_gram4_run32Rows.map Grid.ofRows
private theorem box22604_3_gram4_run32_eq : (box22604_3_gram4_run0.bind (run row22604Orientation.signs 32 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a6829680967164928395624362764287328532)) = box22604_3_gram4_run32 := by decide +kernel

private def box22604_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram4_run32.bind (run row22604Orientation.signs 3 0x85baa8b9b5a9))).map Grid.toRows)
private def box22604_3_gram4_run64 : Option (Grid 12) := box22604_3_gram4_run64Rows.map Grid.ofRows
private theorem box22604_3_gram4_run64_eq : (box22604_3_gram4_run32.bind (run row22604Orientation.signs 3 0x85baa8b9b5a9)) = box22604_3_gram4_run64 := by decide +kernel

private theorem box22604_3_gram4_run : box22604_3_gram3_left.bind (run row22604Orientation.signs 67 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a682968096716492839562436276428732853275328432813242314031732142609830732095106510a89682968096b47570949764736471649283986395624362764242316490639043906190983092309130) = box22604_3_gram4_run64 :=
  run_from_eq row22604Orientation.signs 32 35 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a682968096716492839562436276428732853275328432813242314031732142609830732095106510a89682968096b47570949764736471649283986395624362764242316490639043906190983092309130 box22604_3_gram4_run0_eq (run_from_eq row22604Orientation.signs 32 3 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a6829680967164928395624362764287328532 box22604_3_gram4_run32_eq (box22604_3_gram4_run64_eq))

def box22604_3_gram4 : Tree 12 := .close 67 0x85baa8b9b5a99586b9a5b9749764b983b5736582b482b382b480b273b382b082b532b273b38284614031732164904260b28785a682968096716492839562436276428732853275328432813242314031732142609830732095106510a89682968096b47570949764736471649283986395624362764242316490639043906190983092309130
private theorem box22604_3_gram4_checked : box22604_3_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22604_3_gram4_run (by decide +kernel)

private def box22604_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram3_right.bind (run row22604Orientation.signs 32 0x7194976421539741534140316490439071949764956281325471974140316490439092314031439071949764215397414031649043907194403173207094976461934391639043909130))).map Grid.toRows)
private def box22604_3_gram5_run0 : Option (Grid 12) := box22604_3_gram5_run0Rows.map Grid.ofRows
private theorem box22604_3_gram5_run0_eq : (box22604_3_gram3_right.bind (run row22604Orientation.signs 32 0x7194976421539741534140316490439071949764956281325471974140316490439092314031439071949764215397414031649043907194403173207094976461934391639043909130)) = box22604_3_gram5_run0 := by decide +kernel

private def box22604_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram5_run0.bind (run row22604Orientation.signs 5 0x71949764215397415341))).map Grid.toRows)
private def box22604_3_gram5_run32 : Option (Grid 12) := box22604_3_gram5_run32Rows.map Grid.ofRows
private theorem box22604_3_gram5_run32_eq : (box22604_3_gram5_run0.bind (run row22604Orientation.signs 5 0x71949764215397415341)) = box22604_3_gram5_run32 := by decide +kernel

private theorem box22604_3_gram5_run : box22604_3_gram3_right.bind (run row22604Orientation.signs 37 0x7194976421539741534140316490439071949764956281325471974140316490439092314031439071949764215397414031649043907194403173207094976461934391639043909130) = box22604_3_gram5_run32 :=
  run_from_eq row22604Orientation.signs 32 5 0x7194976421539741534140316490439071949764956281325471974140316490439092314031439071949764215397414031649043907194403173207094976461934391639043909130 box22604_3_gram5_run0_eq (box22604_3_gram5_run32_eq)

private def box22604_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram5_run32 0 0 2 3 (22960865252790) false).map Grid.toRows)
private def box22604_3_gram5_left : Option (Grid 12) := box22604_3_gram5_leftRows.map Grid.ofRows
private theorem box22604_3_gram5_left_eq : splitChild? row22604Orientation.signs box22604_3_gram5_run32 0 0 2 3 (22960865252790) false = box22604_3_gram5_left := by decide +kernel

private def box22604_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram5_run32 0 0 2 3 (22960865252790) true).map Grid.toRows)
private def box22604_3_gram5_right : Option (Grid 12) := box22604_3_gram5_rightRows.map Grid.ofRows
private theorem box22604_3_gram5_right_eq : splitChild? row22604Orientation.signs box22604_3_gram5_run32 0 0 2 3 (22960865252790) true = box22604_3_gram5_right := by decide +kernel

private def box22604_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram5_left.bind (run row22604Orientation.signs 32 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540b287a795719497645471846197418721649095409830719497646193986395626352753284328132803297419231423140317321502164904390426092302130))).map Grid.toRows)
private def box22604_3_gram6_run0 : Option (Grid 12) := box22604_3_gram6_run0Rows.map Grid.ofRows
private theorem box22604_3_gram6_run0_eq : (box22604_3_gram5_left.bind (run row22604Orientation.signs 32 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540b287a795719497645471846197418721649095409830719497646193986395626352753284328132803297419231423140317321502164904390426092302130)) = box22604_3_gram6_run0 := by decide +kernel

private def box22604_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram6_run0.bind (run row22604Orientation.signs 29 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540))).map Grid.toRows)
private def box22604_3_gram6_run32 : Option (Grid 12) := box22604_3_gram6_run32Rows.map Grid.ofRows
private theorem box22604_3_gram6_run32_eq : (box22604_3_gram6_run0.bind (run row22604Orientation.signs 29 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540)) = box22604_3_gram6_run32 := by decide +kernel

private theorem box22604_3_gram6_run : box22604_3_gram5_left.bind (run row22604Orientation.signs 61 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540b287a795719497645471846197418721649095409830719497646193986395626352753284328132803297419231423140317321502164904390426092302130) = box22604_3_gram6_run32 :=
  run_from_eq row22604Orientation.signs 32 29 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540b287a795719497645471846197418721649095409830719497646193986395626352753284328132803297419231423140317321502164904390426092302130 box22604_3_gram6_run0_eq (box22604_3_gram6_run32_eq)

def box22604_3_gram6 : Tree 12 := .close 61 0x83528532825185bab5a9b974b983b382b532b432b273b382b273b382a864b273b382a490b273b382b273b382a052a095a275b273b38273219540b287a795719497645471846197418721649095409830719497646193986395626352753284328132803297419231423140317321502164904390426092302130
private theorem box22604_3_gram6_checked : box22604_3_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_3_gram6_run (by decide +kernel)

private def box22604_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram5_right.bind (run row22604Orientation.signs 32 0xa263a253a3826352a261a351a25165215321a890a9809860a360a16061208296a186a876a795a095619398639753215395626352604298327532813261328032657182619531923142318721762173215321502142602130))).map Grid.toRows)
private def box22604_3_gram7_run0 : Option (Grid 12) := box22604_3_gram7_run0Rows.map Grid.ofRows
private theorem box22604_3_gram7_run0_eq : (box22604_3_gram5_right.bind (run row22604Orientation.signs 32 0xa263a253a3826352a261a351a25165215321a890a9809860a360a16061208296a186a876a795a095619398639753215395626352604298327532813261328032657182619531923142318721762173215321502142602130)) = box22604_3_gram7_run0 := by decide +kernel

private def box22604_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram7_run0.bind (run row22604Orientation.signs 12 0xa263a253a3826352a261a351a25165215321a890a9809860))).map Grid.toRows)
private def box22604_3_gram7_run32 : Option (Grid 12) := box22604_3_gram7_run32Rows.map Grid.ofRows
private theorem box22604_3_gram7_run32_eq : (box22604_3_gram7_run0.bind (run row22604Orientation.signs 12 0xa263a253a3826352a261a351a25165215321a890a9809860)) = box22604_3_gram7_run32 := by decide +kernel

private theorem box22604_3_gram7_run : box22604_3_gram5_right.bind (run row22604Orientation.signs 44 0xa263a253a3826352a261a351a25165215321a890a9809860a360a16061208296a186a876a795a095619398639753215395626352604298327532813261328032657182619531923142318721762173215321502142602130) = box22604_3_gram7_run32 :=
  run_from_eq row22604Orientation.signs 32 12 0xa263a253a3826352a261a351a25165215321a890a9809860a360a16061208296a186a876a795a095619398639753215395626352604298327532813261328032657182619531923142318721762173215321502142602130 box22604_3_gram7_run0_eq (box22604_3_gram7_run32_eq)

def box22604_3_gram7 : Tree 12 := .close 44 0xa263a253a3826352a261a351a25165215321a890a9809860a360a16061208296a186a876a795a095619398639753215395626352604298327532813261328032657182619531923142318721762173215321502142602130
private theorem box22604_3_gram7_checked : box22604_3_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram7_run (by decide +kernel)

def box22604_3_gram5 : Tree 12 := .split 37 0x7194976421539741534140316490439071949764956281325471974140316490439092314031439071949764215397414031649043907194403173207094976461934391639043909130 2 3 (22960865252790) box22604_3_gram6 box22604_3_gram7
private theorem box22604_3_gram5_checked : box22604_3_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_3_gram5_run box22604_3_gram5_left_eq box22604_3_gram5_right_eq box22604_3_gram6_checked box22604_3_gram7_checked

def box22604_3_gram3 : Tree 12 := .split 5 0x91606132635280322130 0 9 (28815969693017) box22604_3_gram4 box22604_3_gram5
private theorem box22604_3_gram3_checked : box22604_3_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram3_run box22604_3_gram3_left_eq box22604_3_gram3_right_eq box22604_3_gram4_checked box22604_3_gram5_checked

private def box22604_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_3_gram8_run0 : Option (Grid 12) := box22604_3_gram8_run0Rows.map Grid.ofRows
private theorem box22604_3_gram8_run0_eq : (box22604_3_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_3_gram8_run0 := by decide +kernel

private theorem box22604_3_gram8_run : box22604_3_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_3_gram8_run0 :=
  box22604_3_gram8_run0_eq

def box22604_3_gram8 : Tree 12 := .close 2 0x50212130
private theorem box22604_3_gram8_checked : box22604_3_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram8_run (by decide +kernel)

def box22604_3_gram2 : Tree 12 := .split 5 0x65405471849661746490 2 3 (29093465348938) box22604_3_gram3 box22604_3_gram8
private theorem box22604_3_gram2_checked : box22604_3_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram2_run box22604_3_gram2_left_eq box22604_3_gram2_right_eq box22604_3_gram3_checked box22604_3_gram8_checked

private def box22604_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram1_right.bind (run row22604Orientation.signs 4 0x4391913084969140))).map Grid.toRows)
private def box22604_3_gram9_run0 : Option (Grid 12) := box22604_3_gram9_run0Rows.map Grid.ofRows
private theorem box22604_3_gram9_run0_eq : (box22604_3_gram1_right.bind (run row22604Orientation.signs 4 0x4391913084969140)) = box22604_3_gram9_run0 := by decide +kernel

private theorem box22604_3_gram9_run : box22604_3_gram1_right.bind (run row22604Orientation.signs 4 0x4391913084969140) = box22604_3_gram9_run0 :=
  box22604_3_gram9_run0_eq

private def box22604_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram9_run0 0 0 2 3 (29093465348938) false).map Grid.toRows)
private def box22604_3_gram9_left : Option (Grid 12) := box22604_3_gram9_leftRows.map Grid.ofRows
private theorem box22604_3_gram9_left_eq : splitChild? row22604Orientation.signs box22604_3_gram9_run0 0 0 2 3 (29093465348938) false = box22604_3_gram9_left := by decide +kernel

private def box22604_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram9_run0 0 0 2 3 (29093465348938) true).map Grid.toRows)
private def box22604_3_gram9_right : Option (Grid 12) := box22604_3_gram9_rightRows.map Grid.ofRows
private theorem box22604_3_gram9_right_eq : splitChild? row22604Orientation.signs box22604_3_gram9_run0 0 0 2 3 (29093465348938) true = box22604_3_gram9_right := by decide +kernel

private def box22604_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram9_left.bind (run row22604Orientation.signs 1 0xb175))).map Grid.toRows)
private def box22604_3_gram10_run0 : Option (Grid 12) := box22604_3_gram10_run0Rows.map Grid.ofRows
private theorem box22604_3_gram10_run0_eq : (box22604_3_gram9_left.bind (run row22604Orientation.signs 1 0xb175)) = box22604_3_gram10_run0 := by decide +kernel

private theorem box22604_3_gram10_run : box22604_3_gram9_left.bind (run row22604Orientation.signs 1 0xb175) = box22604_3_gram10_run0 :=
  box22604_3_gram10_run0_eq

private def box22604_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram10_run0 0 0 0 9 (52791378765769) false).map Grid.toRows)
private def box22604_3_gram10_left : Option (Grid 12) := box22604_3_gram10_leftRows.map Grid.ofRows
private theorem box22604_3_gram10_left_eq : splitChild? row22604Orientation.signs box22604_3_gram10_run0 0 0 0 9 (52791378765769) false = box22604_3_gram10_left := by decide +kernel

private def box22604_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram10_run0 0 0 0 9 (52791378765769) true).map Grid.toRows)
private def box22604_3_gram10_right : Option (Grid 12) := box22604_3_gram10_rightRows.map Grid.ofRows
private theorem box22604_3_gram10_right_eq : splitChild? row22604Orientation.signs box22604_3_gram10_run0 0 0 0 9 (52791378765769) true = box22604_3_gram10_right := by decide +kernel

private def box22604_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram10_left.bind (run row22604Orientation.signs 18 0x719454719741954173417194617497645471974164907194976440316490439061909130))).map Grid.toRows)
private def box22604_3_gram11_run0 : Option (Grid 12) := box22604_3_gram11_run0Rows.map Grid.ofRows
private theorem box22604_3_gram11_run0_eq : (box22604_3_gram10_left.bind (run row22604Orientation.signs 18 0x719454719741954173417194617497645471974164907194976440316490439061909130)) = box22604_3_gram11_run0 := by decide +kernel

private theorem box22604_3_gram11_run : box22604_3_gram10_left.bind (run row22604Orientation.signs 18 0x719454719741954173417194617497645471974164907194976440316490439061909130) = box22604_3_gram11_run0 :=
  box22604_3_gram11_run0_eq

private def box22604_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram11_run0 0 0 2 3 (22960865252790) false).map Grid.toRows)
private def box22604_3_gram11_left : Option (Grid 12) := box22604_3_gram11_leftRows.map Grid.ofRows
private theorem box22604_3_gram11_left_eq : splitChild? row22604Orientation.signs box22604_3_gram11_run0 0 0 2 3 (22960865252790) false = box22604_3_gram11_left := by decide +kernel

private def box22604_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram11_run0 0 0 2 3 (22960865252790) true).map Grid.toRows)
private def box22604_3_gram11_right : Option (Grid 12) := box22604_3_gram11_rightRows.map Grid.ofRows
private theorem box22604_3_gram11_right_eq : splitChild? row22604Orientation.signs box22604_3_gram11_run0 0 0 2 3 (22960865252790) true = box22604_3_gram11_right := by decide +kernel

private def box22604_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram11_left.bind (run row22604Orientation.signs 20 0xb382b287873273414031439040314390403143906352853281328032403187217321439065402130))).map Grid.toRows)
private def box22604_3_gram12_run0 : Option (Grid 12) := box22604_3_gram12_run0Rows.map Grid.ofRows
private theorem box22604_3_gram12_run0_eq : (box22604_3_gram11_left.bind (run row22604Orientation.signs 20 0xb382b287873273414031439040314390403143906352853281328032403187217321439065402130)) = box22604_3_gram12_run0 := by decide +kernel

private theorem box22604_3_gram12_run : box22604_3_gram11_left.bind (run row22604Orientation.signs 20 0xb382b287873273414031439040314390403143906352853281328032403187217321439065402130) = box22604_3_gram12_run0 :=
  box22604_3_gram12_run0_eq

private def box22604_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram12_run0 0 0 0 9 (46797526497581) false).map Grid.toRows)
private def box22604_3_gram12_left : Option (Grid 12) := box22604_3_gram12_leftRows.map Grid.ofRows
private theorem box22604_3_gram12_left_eq : splitChild? row22604Orientation.signs box22604_3_gram12_run0 0 0 0 9 (46797526497581) false = box22604_3_gram12_left := by decide +kernel

private def box22604_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram12_run0 0 0 0 9 (46797526497581) true).map Grid.toRows)
private def box22604_3_gram12_right : Option (Grid 12) := box22604_3_gram12_rightRows.map Grid.ofRows
private theorem box22604_3_gram12_right_eq : splitChild? row22604Orientation.signs box22604_3_gram12_run0 0 0 0 9 (46797526497581) true = box22604_3_gram12_right := by decide +kernel

private def box22604_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram12_left.bind (run row22604Orientation.signs 32 0xb283b2738253b3827382b37287b1b281b27173415341439085b7b175719487327532b1329741734140314390b5a9b2877194b9749764b98398638732b532b432439197419541734154314231403164906390439098309130))).map Grid.toRows)
private def box22604_3_gram13_run0 : Option (Grid 12) := box22604_3_gram13_run0Rows.map Grid.ofRows
private theorem box22604_3_gram13_run0_eq : (box22604_3_gram12_left.bind (run row22604Orientation.signs 32 0xb283b2738253b3827382b37287b1b281b27173415341439085b7b175719487327532b1329741734140314390b5a9b2877194b9749764b98398638732b532b432439197419541734154314231403164906390439098309130)) = box22604_3_gram13_run0 := by decide +kernel

private def box22604_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram13_run0.bind (run row22604Orientation.signs 12 0xb283b2738253b3827382b37287b1b281b271734153414390))).map Grid.toRows)
private def box22604_3_gram13_run32 : Option (Grid 12) := box22604_3_gram13_run32Rows.map Grid.ofRows
private theorem box22604_3_gram13_run32_eq : (box22604_3_gram13_run0.bind (run row22604Orientation.signs 12 0xb283b2738253b3827382b37287b1b281b271734153414390)) = box22604_3_gram13_run32 := by decide +kernel

private theorem box22604_3_gram13_run : box22604_3_gram12_left.bind (run row22604Orientation.signs 44 0xb283b2738253b3827382b37287b1b281b27173415341439085b7b175719487327532b1329741734140314390b5a9b2877194b9749764b98398638732b532b432439197419541734154314231403164906390439098309130) = box22604_3_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 12 0xb283b2738253b3827382b37287b1b281b27173415341439085b7b175719487327532b1329741734140314390b5a9b2877194b9749764b98398638732b532b432439197419541734154314231403164906390439098309130 box22604_3_gram13_run0_eq (box22604_3_gram13_run32_eq)

def box22604_3_gram13 : Tree 12 := .close 44 0xb283b2738253b3827382b37287b1b281b27173415341439085b7b175719487327532b1329741734140314390b5a9b2877194b9749764b98398638732b532b432439197419541734154314231403164906390439098309130
private theorem box22604_3_gram13_checked : box22604_3_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box22604_3_gram13_run (by decide +kernel)

private def box22604_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram12_right.bind (run row22604Orientation.signs 19 0x85b78732753273414390b5a97194b974b983b532b43297419541543142314031439098309130))).map Grid.toRows)
private def box22604_3_gram14_run0 : Option (Grid 12) := box22604_3_gram14_run0Rows.map Grid.ofRows
private theorem box22604_3_gram14_run0_eq : (box22604_3_gram12_right.bind (run row22604Orientation.signs 19 0x85b78732753273414390b5a97194b974b983b532b43297419541543142314031439098309130)) = box22604_3_gram14_run0 := by decide +kernel

private theorem box22604_3_gram14_run : box22604_3_gram12_right.bind (run row22604Orientation.signs 19 0x85b78732753273414390b5a97194b974b983b532b43297419541543142314031439098309130) = box22604_3_gram14_run0 :=
  box22604_3_gram14_run0_eq

def box22604_3_gram14 : Tree 12 := .close 19 0x85b78732753273414390b5a97194b974b983b532b43297419541543142314031439098309130
private theorem box22604_3_gram14_checked : box22604_3_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram14_run (by decide +kernel)

def box22604_3_gram12 : Tree 12 := .split 20 0xb382b287873273414031439040314390403143906352853281328032403187217321439065402130 0 9 (46797526497581) box22604_3_gram13 box22604_3_gram14
private theorem box22604_3_gram12_checked : box22604_3_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram12_run box22604_3_gram12_left_eq box22604_3_gram12_right_eq box22604_3_gram13_checked box22604_3_gram14_checked

private def box22604_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram11_right.bind (run row22604Orientation.signs 30 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a095635275328032974195319231403187217621732153215021439065402130))).map Grid.toRows)
private def box22604_3_gram15_run0 : Option (Grid 12) := box22604_3_gram15_run0Rows.map Grid.ofRows
private theorem box22604_3_gram15_run0_eq : (box22604_3_gram11_right.bind (run row22604Orientation.signs 30 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a095635275328032974195319231403187217621732153215021439065402130)) = box22604_3_gram15_run0 := by decide +kernel

private theorem box22604_3_gram15_run : box22604_3_gram11_right.bind (run row22604Orientation.signs 30 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a095635275328032974195319231403187217621732153215021439065402130) = box22604_3_gram15_run0 :=
  box22604_3_gram15_run0_eq

def box22604_3_gram15 : Tree 12 := .close 30 0xa283a253a382a890a390a290a9809860a340a430a386a876a376a795a095635275328032974195319231403187217621732153215021439065402130
private theorem box22604_3_gram15_checked : box22604_3_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram15_run (by decide +kernel)

def box22604_3_gram11 : Tree 12 := .split 18 0x719454719741954173417194617497645471974164907194976440316490439061909130 2 3 (22960865252790) box22604_3_gram12 box22604_3_gram15
private theorem box22604_3_gram11_checked : box22604_3_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram11_run box22604_3_gram11_left_eq box22604_3_gram11_right_eq box22604_3_gram12_checked box22604_3_gram15_checked

private def box22604_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram10_right.bind (run row22604Orientation.signs 32 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a7957395719497535471435197419541534154314031439073957194975354714351974195415341543140314390739571949753547143519741954153414031719497535471435197419541734153417194975354719741954173415431a296719497534391954173415431439092309130))).map Grid.toRows)
private def box22604_3_gram16_run0 : Option (Grid 12) := box22604_3_gram16_run0Rows.map Grid.ofRows
private theorem box22604_3_gram16_run0_eq : (box22604_3_gram10_right.bind (run row22604Orientation.signs 32 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a7957395719497535471435197419541534154314031439073957194975354714351974195415341543140314390739571949753547143519741954153414031719497535471435197419541734153417194975354719741954173415431a296719497534391954173415431439092309130)) = box22604_3_gram16_run0 := by decide +kernel

private def box22604_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram16_run0.bind (run row22604Orientation.signs 32 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a795739571949753547143519741954153415431403143907395719497535471435197419541534154314031439073957194))).map Grid.toRows)
private def box22604_3_gram16_run32 : Option (Grid 12) := box22604_3_gram16_run32Rows.map Grid.ofRows
private theorem box22604_3_gram16_run32_eq : (box22604_3_gram16_run0.bind (run row22604Orientation.signs 32 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a795739571949753547143519741954153415431403143907395719497535471435197419541534154314031439073957194)) = box22604_3_gram16_run32 := by decide +kernel

private def box22604_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram16_run32.bind (run row22604Orientation.signs 27 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a275719497538732813254714351))).map Grid.toRows)
private def box22604_3_gram16_run64 : Option (Grid 12) := box22604_3_gram16_run64Rows.map Grid.ofRows
private theorem box22604_3_gram16_run64_eq : (box22604_3_gram16_run32.bind (run row22604Orientation.signs 27 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a275719497538732813254714351)) = box22604_3_gram16_run64 := by decide +kernel

private theorem box22604_3_gram16_run : box22604_3_gram10_right.bind (run row22604Orientation.signs 91 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a7957395719497535471435197419541534154314031439073957194975354714351974195415341543140314390739571949753547143519741954153414031719497535471435197419541734153417194975354719741954173415431a296719497534391954173415431439092309130) = box22604_3_gram16_run64 :=
  run_from_eq row22604Orientation.signs 32 59 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a7957395719497535471435197419541534154314031439073957194975354714351974195415341543140314390739571949753547143519741954153414031719497535471435197419541734153417194975354719741954173415431a296719497534391954173415431439092309130 box22604_3_gram16_run0_eq (run_from_eq row22604Orientation.signs 32 27 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a795739571949753547143519741954153415431403143907395719497535471435197419541534154314031439073957194 box22604_3_gram16_run32_eq (box22604_3_gram16_run64_eq))

private def box22604_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram16_run64 0 0 2 3 (22960865252790) false).map Grid.toRows)
private def box22604_3_gram16_left : Option (Grid 12) := box22604_3_gram16_leftRows.map Grid.ofRows
private theorem box22604_3_gram16_left_eq : splitChild? row22604Orientation.signs box22604_3_gram16_run64 0 0 2 3 (22960865252790) false = box22604_3_gram16_left := by decide +kernel

private def box22604_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_3_gram16_run64 0 0 2 3 (22960865252790) true).map Grid.toRows)
private def box22604_3_gram16_right : Option (Grid 12) := box22604_3_gram16_rightRows.map Grid.ofRows
private theorem box22604_3_gram16_right_eq : splitChild? row22604Orientation.signs box22604_3_gram16_run64 0 0 2 3 (22960865252790) true = box22604_3_gram16_right := by decide +kernel

private def box22604_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram16_left.bind (run row22604Orientation.signs 23 0x85b787327341b5a97194b974b9839753b3829832b53285327532b432974195415431923142317321439092302130))).map Grid.toRows)
private def box22604_3_gram17_run0 : Option (Grid 12) := box22604_3_gram17_run0Rows.map Grid.ofRows
private theorem box22604_3_gram17_run0_eq : (box22604_3_gram16_left.bind (run row22604Orientation.signs 23 0x85b787327341b5a97194b974b9839753b3829832b53285327532b432974195415431923142317321439092302130)) = box22604_3_gram17_run0 := by decide +kernel

private theorem box22604_3_gram17_run : box22604_3_gram16_left.bind (run row22604Orientation.signs 23 0x85b787327341b5a97194b974b9839753b3829832b53285327532b432974195415431923142317321439092302130) = box22604_3_gram17_run0 :=
  box22604_3_gram17_run0_eq

def box22604_3_gram17 : Tree 12 := .close 23 0x85b787327341b5a97194b974b9839753b3829832b53285327532b432974195415431923142317321439092302130
private theorem box22604_3_gram17_checked : box22604_3_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box22604_3_gram17_run (by decide +kernel)

private def box22604_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram16_right.bind (run row22604Orientation.signs 32 0xa083a053a382a25180215021a180a860a840a12084b78296a395a295a095a3542153a36263529832b43284328132803254719531543192314231872153215021a490439065402130))).map Grid.toRows)
private def box22604_3_gram18_run0 : Option (Grid 12) := box22604_3_gram18_run0Rows.map Grid.ofRows
private theorem box22604_3_gram18_run0_eq : (box22604_3_gram16_right.bind (run row22604Orientation.signs 32 0xa083a053a382a25180215021a180a860a840a12084b78296a395a295a095a3542153a36263529832b43284328132803254719531543192314231872153215021a490439065402130)) = box22604_3_gram18_run0 := by decide +kernel

private def box22604_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram18_run0.bind (run row22604Orientation.signs 4 0xa083a053a382a251))).map Grid.toRows)
private def box22604_3_gram18_run32 : Option (Grid 12) := box22604_3_gram18_run32Rows.map Grid.ofRows
private theorem box22604_3_gram18_run32_eq : (box22604_3_gram18_run0.bind (run row22604Orientation.signs 4 0xa083a053a382a251)) = box22604_3_gram18_run32 := by decide +kernel

private theorem box22604_3_gram18_run : box22604_3_gram16_right.bind (run row22604Orientation.signs 36 0xa083a053a382a25180215021a180a860a840a12084b78296a395a295a095a3542153a36263529832b43284328132803254719531543192314231872153215021a490439065402130) = box22604_3_gram18_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0xa083a053a382a25180215021a180a860a840a12084b78296a395a295a095a3542153a36263529832b43284328132803254719531543192314231872153215021a490439065402130 box22604_3_gram18_run0_eq (box22604_3_gram18_run32_eq)

def box22604_3_gram18 : Tree 12 := .close 36 0xa083a053a382a25180215021a180a860a840a12084b78296a395a295a095a3542153a36263529832b43284328132803254719531543192314231872153215021a490439065402130
private theorem box22604_3_gram18_checked : box22604_3_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram18_run (by decide +kernel)

def box22604_3_gram16 : Tree 12 := .split 91 0x40314390a095a275719497532153b382a05243519741954153415431503140314390b287a7957395a2757194975387328132547143519741954153415431403187214390a7957395719497535471435197419541534154314031439073957194975354714351974195415341543140314390739571949753547143519741954153414031719497535471435197419541734153417194975354719741954173415431a296719497534391954173415431439092309130 2 3 (22960865252790) box22604_3_gram17 box22604_3_gram18
private theorem box22604_3_gram16_checked : box22604_3_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box22604_3_gram16_run box22604_3_gram16_left_eq box22604_3_gram16_right_eq box22604_3_gram17_checked box22604_3_gram18_checked

def box22604_3_gram10 : Tree 12 := .split 1 0xb175 0 9 (52791378765769) box22604_3_gram11 box22604_3_gram16
private theorem box22604_3_gram10_checked : box22604_3_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram10_run box22604_3_gram10_left_eq box22604_3_gram10_right_eq box22604_3_gram11_checked box22604_3_gram16_checked

private def box22604_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram9_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_3_gram19_run0 : Option (Grid 12) := box22604_3_gram19_run0Rows.map Grid.ofRows
private theorem box22604_3_gram19_run0_eq : (box22604_3_gram9_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_3_gram19_run0 := by decide +kernel

private theorem box22604_3_gram19_run : box22604_3_gram9_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_3_gram19_run0 :=
  box22604_3_gram19_run0_eq

def box22604_3_gram19 : Tree 12 := .close 2 0x50212130
private theorem box22604_3_gram19_checked : box22604_3_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram19_run (by decide +kernel)

def box22604_3_gram9 : Tree 12 := .split 4 0x4391913084969140 2 3 (29093465348938) box22604_3_gram10 box22604_3_gram19
private theorem box22604_3_gram9_checked : box22604_3_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_3_gram9_run box22604_3_gram9_left_eq box22604_3_gram9_right_eq box22604_3_gram10_checked box22604_3_gram19_checked

def box22604_3_gram1 : Tree 12 := .split 2 0x50212130 0 9 (40803674229393) box22604_3_gram2 box22604_3_gram9
private theorem box22604_3_gram1_checked : box22604_3_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_3_gram1_run box22604_3_gram1_left_eq box22604_3_gram1_right_eq box22604_3_gram2_checked box22604_3_gram9_checked

private def box22604_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_3_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_3_gram20_run0 : Option (Grid 12) := box22604_3_gram20_run0Rows.map Grid.ofRows
private theorem box22604_3_gram20_run0_eq : (box22604_3_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_3_gram20_run0 := by decide +kernel

private theorem box22604_3_gram20_run : box22604_3_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_3_gram20_run0 :=
  box22604_3_gram20_run0_eq

def box22604_3_gram20 : Tree 12 := .close 1 0x3120
private theorem box22604_3_gram20_checked : box22604_3_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_3_gram20_run (by decide +kernel)

def box22604_3_gram0 : Tree 12 := .split 10 0x21533210a4967154215373518531649032802130 2 3 (41358665541235) box22604_3_gram1 box22604_3_gram20
private theorem box22604_3_gram0_checked : box22604_3_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_3_start = true :=
  Tree.checkToFrom_split_eq box22604_3_gram0_run box22604_3_gram0_left_eq box22604_3_gram0_right_eq box22604_3_gram1_checked box22604_3_gram20_checked

def box22604_3 : CoherenceTree 12 := .box box22604_3_gram0

theorem box22604_3_checked : box22604_3.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box22604_3_gram0)
    box22604_3_start_eq box22604_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
