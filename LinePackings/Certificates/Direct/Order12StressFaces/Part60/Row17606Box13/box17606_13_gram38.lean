module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

/-! # Gram checks for row 17606 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_13_gram38_run : box17606_13_gram22_right.bind (run row17606Orientation.signs 0 0x0) = box17606_13_gram22_right :=
  run_from_zero row17606Orientation.signs 0 box17606_13_gram22_right

private def box17606_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram22_right 0 0 1 5 (164640929912196) false).map Grid.toRows)
private def box17606_13_gram38_left : Option (Grid 12) := box17606_13_gram38_leftRows.map Grid.ofRows
private theorem box17606_13_gram38_left_eq : splitChild? row17606Orientation.signs box17606_13_gram22_right 0 0 1 5 (164640929912196) false = box17606_13_gram38_left := by decide +kernel

private def box17606_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram22_right 0 0 1 5 (164640929912196) true).map Grid.toRows)
private def box17606_13_gram38_right : Option (Grid 12) := box17606_13_gram38_rightRows.map Grid.ofRows
private theorem box17606_13_gram38_right_eq : splitChild? row17606Orientation.signs box17606_13_gram22_right 0 0 1 5 (164640929912196) true = box17606_13_gram38_right := by decide +kernel

private def box17606_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram38_left.bind (run row17606Orientation.signs 12 0x40314310403143104031431040314310b154405242512150))).map Grid.toRows)
private def box17606_13_gram39_run0 : Option (Grid 12) := box17606_13_gram39_run0Rows.map Grid.ofRows
private theorem box17606_13_gram39_run0_eq : (box17606_13_gram38_left.bind (run row17606Orientation.signs 12 0x40314310403143104031431040314310b154405242512150)) = box17606_13_gram39_run0 := by decide +kernel

private theorem box17606_13_gram39_run : box17606_13_gram38_left.bind (run row17606Orientation.signs 12 0x40314310403143104031431040314310b154405242512150) = box17606_13_gram39_run0 :=
  box17606_13_gram39_run0_eq

private def box17606_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram39_run0 0 0 0 5 (186800457873884) false).map Grid.toRows)
private def box17606_13_gram39_left : Option (Grid 12) := box17606_13_gram39_leftRows.map Grid.ofRows
private theorem box17606_13_gram39_left_eq : splitChild? row17606Orientation.signs box17606_13_gram39_run0 0 0 0 5 (186800457873884) false = box17606_13_gram39_left := by decide +kernel

private def box17606_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram39_run0 0 0 0 5 (186800457873884) true).map Grid.toRows)
private def box17606_13_gram39_right : Option (Grid 12) := box17606_13_gram39_rightRows.map Grid.ofRows
private theorem box17606_13_gram39_right_eq : splitChild? row17606Orientation.signs box17606_13_gram39_run0 0 0 0 5 (186800457873884) true = box17606_13_gram39_right := by decide +kernel

private def box17606_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram39_left.bind (run row17606Orientation.signs 32 0x954391436352432194604260425340524031432132404253405240314321324042534031432132404253405240314321425032404052403185214321425032406052405282b1425021505310))).map Grid.toRows)
private def box17606_13_gram40_run0 : Option (Grid 12) := box17606_13_gram40_run0Rows.map Grid.ofRows
private theorem box17606_13_gram40_run0_eq : (box17606_13_gram39_left.bind (run row17606Orientation.signs 32 0x954391436352432194604260425340524031432132404253405240314321324042534031432132404253405240314321425032404052403185214321425032406052405282b1425021505310)) = box17606_13_gram40_run0 := by decide +kernel

private def box17606_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram40_run0.bind (run row17606Orientation.signs 6 0x954391436352432194604260))).map Grid.toRows)
private def box17606_13_gram40_run32 : Option (Grid 12) := box17606_13_gram40_run32Rows.map Grid.ofRows
private theorem box17606_13_gram40_run32_eq : (box17606_13_gram40_run0.bind (run row17606Orientation.signs 6 0x954391436352432194604260)) = box17606_13_gram40_run32 := by decide +kernel

private theorem box17606_13_gram40_run : box17606_13_gram39_left.bind (run row17606Orientation.signs 38 0x954391436352432194604260425340524031432132404253405240314321324042534031432132404253405240314321425032404052403185214321425032406052405282b1425021505310) = box17606_13_gram40_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0x954391436352432194604260425340524031432132404253405240314321324042534031432132404253405240314321425032404052403185214321425032406052405282b1425021505310 box17606_13_gram40_run0_eq (box17606_13_gram40_run32_eq)

private def box17606_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram40_run32 0 0 1 5 (142481401950508) false).map Grid.toRows)
private def box17606_13_gram40_left : Option (Grid 12) := box17606_13_gram40_leftRows.map Grid.ofRows
private theorem box17606_13_gram40_left_eq : splitChild? row17606Orientation.signs box17606_13_gram40_run32 0 0 1 5 (142481401950508) false = box17606_13_gram40_left := by decide +kernel

private def box17606_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram40_run32 0 0 1 5 (142481401950508) true).map Grid.toRows)
private def box17606_13_gram40_right : Option (Grid 12) := box17606_13_gram40_rightRows.map Grid.ofRows
private theorem box17606_13_gram40_right_eq : splitChild? row17606Orientation.signs box17606_13_gram40_run32 0 0 1 5 (142481401950508) true = box17606_13_gram40_right := by decide +kernel

private def box17606_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram40_left.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b5639573858693619380939853425391539043b6428642753285b182b1403143219560946063403240431084b57385b1548453825342539043615285b1405140314321215032405310))).map Grid.toRows)
private def box17606_13_gram41_run0 : Option (Grid 12) := box17606_13_gram41_run0Rows.map Grid.ofRows
private theorem box17606_13_gram41_run0_eq : (box17606_13_gram40_left.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b5639573858693619380939853425391539043b6428642753285b182b1403143219560946063403240431084b57385b1548453825342539043615285b1405140314321215032405310)) = box17606_13_gram41_run0 := by decide +kernel

private def box17606_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram41_run0.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b56395738586936193))).map Grid.toRows)
private def box17606_13_gram41_run32 : Option (Grid 12) := box17606_13_gram41_run32Rows.map Grid.ofRows
private theorem box17606_13_gram41_run32_eq : (box17606_13_gram41_run0.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b56395738586936193)) = box17606_13_gram41_run32 := by decide +kernel

private def box17606_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram41_run32.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a543904380437532))).map Grid.toRows)
private def box17606_13_gram41_run64 : Option (Grid 12) := box17606_13_gram41_run64Rows.map Grid.ofRows
private theorem box17606_13_gram41_run64_eq : (box17606_13_gram41_run32.bind (run row17606Orientation.signs 32 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a543904380437532)) = box17606_13_gram41_run64 := by decide +kernel

private def box17606_13_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram41_run64.bind (run row17606Orientation.signs 21 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b1))).map Grid.toRows)
private def box17606_13_gram41_run96 : Option (Grid 12) := box17606_13_gram41_run96Rows.map Grid.ofRows
private theorem box17606_13_gram41_run96_eq : (box17606_13_gram41_run64.bind (run row17606Orientation.signs 21 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b1)) = box17606_13_gram41_run96 := by decide +kernel

private theorem box17606_13_gram41_run : box17606_13_gram40_left.bind (run row17606Orientation.signs 117 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b5639573858693619380939853425391539043b6428642753285b182b1403143219560946063403240431084b57385b1548453825342539043615285b1405140314321215032405310) = box17606_13_gram41_run96 :=
  run_from_eq row17606Orientation.signs 32 85 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b5639573858693619380939853425391539043b6428642753285b182b1403143219560946063403240431084b57385b1548453825342539043615285b1405140314321215032405310 box17606_13_gram41_run0_eq (run_from_eq row17606Orientation.signs 32 53 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b56395738586936193 box17606_13_gram41_run32_eq (run_from_eq row17606Orientation.signs 32 21 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a543904380437532 box17606_13_gram41_run64_eq (box17606_13_gram41_run96_eq)))

def box17606_13_gram41 : Tree 12 := .close 117 0x40314321324043a9a3754253a5437532403143219460324073a5a3957385a3754253a5439043753285b140314321946032409586a3957385a375815498534253a5439043753286b140314321869094603240958684b5a3957385a375619398534253a54390438043753286b185b1403143218690634032409586a39563957385a375815461939853425390438043753286b1403143218690956094606340324084b5639573858693619380939853425391539043b6428642753285b182b1403143219560946063403240431084b57385b1548453825342539043615285b1405140314321215032405310
private theorem box17606_13_gram41_checked : box17606_13_gram41.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram41_run (by decide +kernel)

private def box17606_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram40_right.bind (run row17606Orientation.signs 32 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b3814031432132407385815442534052753240314321324084b5738585b14031432181544253324084b585b14031b32143218154324084b585b14031815484b585b1b15421545310))).map Grid.toRows)
private def box17606_13_gram42_run0 : Option (Grid 12) := box17606_13_gram42_run0Rows.map Grid.ofRows
private theorem box17606_13_gram42_run0_eq : (box17606_13_gram40_right.bind (run row17606Orientation.signs 32 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b3814031432132407385815442534052753240314321324084b5738585b14031432181544253324084b585b14031b32143218154324084b585b14031815484b585b1b15421545310)) = box17606_13_gram42_run0 := by decide +kernel

private def box17606_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram42_run0.bind (run row17606Orientation.signs 32 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b381403143213240))).map Grid.toRows)
private def box17606_13_gram42_run32 : Option (Grid 12) := box17606_13_gram42_run32Rows.map Grid.ofRows
private theorem box17606_13_gram42_run32_eq : (box17606_13_gram42_run0.bind (run row17606Orientation.signs 32 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b381403143213240)) = box17606_13_gram42_run32 := by decide +kernel

private def box17606_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram42_run32.bind (run row17606Orientation.signs 2 0x53b884b5))).map Grid.toRows)
private def box17606_13_gram42_run64 : Option (Grid 12) := box17606_13_gram42_run64Rows.map Grid.ofRows
private theorem box17606_13_gram42_run64_eq : (box17606_13_gram42_run32.bind (run row17606Orientation.signs 2 0x53b884b5)) = box17606_13_gram42_run64 := by decide +kernel

private theorem box17606_13_gram42_run : box17606_13_gram40_right.bind (run row17606Orientation.signs 66 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b3814031432132407385815442534052753240314321324084b5738585b14031432181544253324084b585b14031b32143218154324084b585b14031815484b585b1b15421545310) = box17606_13_gram42_run64 :=
  run_from_eq row17606Orientation.signs 32 34 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b3814031432132407385815442534052753240314321324084b5738585b14031432181544253324084b585b14031b32143218154324084b585b14031815484b585b1b15421545310 box17606_13_gram42_run0_eq (run_from_eq row17606Orientation.signs 32 2 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b381403143213240 box17606_13_gram42_run32_eq (box17606_13_gram42_run64_eq))

private def box17606_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram42_run64 0 0 0 5 (175720693893040) false).map Grid.toRows)
private def box17606_13_gram42_left : Option (Grid 12) := box17606_13_gram42_leftRows.map Grid.ofRows
private theorem box17606_13_gram42_left_eq : splitChild? row17606Orientation.signs box17606_13_gram42_run64 0 0 0 5 (175720693893040) false = box17606_13_gram42_left := by decide +kernel

private def box17606_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram42_run64 0 0 0 5 (175720693893040) true).map Grid.toRows)
private def box17606_13_gram42_right : Option (Grid 12) := box17606_13_gram42_rightRows.map Grid.ofRows
private theorem box17606_13_gram42_right_eq : splitChild? row17606Orientation.signs box17606_13_gram42_run64 0 0 0 5 (175720693893040) true = box17606_13_gram42_right := by decide +kernel

private def box17606_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram42_left.bind (run row17606Orientation.signs 32 0x7395738585b497a494a39753845374537532432195609460324074a994a784b597a573a5a395a3857385a87585b4a584975384537453425390436052405275324031432195609460215032405310))).map Grid.toRows)
private def box17606_13_gram43_run0 : Option (Grid 12) := box17606_13_gram43_run0Rows.map Grid.ofRows
private theorem box17606_13_gram43_run0_eq : (box17606_13_gram42_left.bind (run row17606Orientation.signs 32 0x7395738585b497a494a39753845374537532432195609460324074a994a784b597a573a5a395a3857385a87585b4a584975384537453425390436052405275324031432195609460215032405310)) = box17606_13_gram43_run0 := by decide +kernel

private def box17606_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram43_run0.bind (run row17606Orientation.signs 7 0x7395738585b497a494a397538453))).map Grid.toRows)
private def box17606_13_gram43_run32 : Option (Grid 12) := box17606_13_gram43_run32Rows.map Grid.ofRows
private theorem box17606_13_gram43_run32_eq : (box17606_13_gram43_run0.bind (run row17606Orientation.signs 7 0x7395738585b497a494a397538453)) = box17606_13_gram43_run32 := by decide +kernel

private theorem box17606_13_gram43_run : box17606_13_gram42_left.bind (run row17606Orientation.signs 39 0x7395738585b497a494a39753845374537532432195609460324074a994a784b597a573a5a395a3857385a87585b4a584975384537453425390436052405275324031432195609460215032405310) = box17606_13_gram43_run32 :=
  run_from_eq row17606Orientation.signs 32 7 0x7395738585b497a494a39753845374537532432195609460324074a994a784b597a573a5a395a3857385a87585b4a584975384537453425390436052405275324031432195609460215032405310 box17606_13_gram43_run0_eq (box17606_13_gram43_run32_eq)

def box17606_13_gram43 : Tree 12 := .close 39 0x7395738585b497a494a39753845374537532432195609460324074a994a784b597a573a5a395a3857385a87585b4a584975384537453425390436052405275324031432195609460215032405310
private theorem box17606_13_gram43_checked : box17606_13_gram43.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram43_run (by decide +kernel)

private def box17606_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram42_right.bind (run row17606Orientation.signs 15 0x304143a9a385a87585b4a584845340626052753243216450215032405310))).map Grid.toRows)
private def box17606_13_gram44_run0 : Option (Grid 12) := box17606_13_gram44_run0Rows.map Grid.ofRows
private theorem box17606_13_gram44_run0_eq : (box17606_13_gram42_right.bind (run row17606Orientation.signs 15 0x304143a9a385a87585b4a584845340626052753243216450215032405310)) = box17606_13_gram44_run0 := by decide +kernel

private theorem box17606_13_gram44_run : box17606_13_gram42_right.bind (run row17606Orientation.signs 15 0x304143a9a385a87585b4a584845340626052753243216450215032405310) = box17606_13_gram44_run0 :=
  box17606_13_gram44_run0_eq

def box17606_13_gram44 : Tree 12 := .close 15 0x304143a9a385a87585b4a584845340626052753243216450215032405310
private theorem box17606_13_gram44_checked : box17606_13_gram44.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram44_run (by decide +kernel)

def box17606_13_gram42 : Tree 12 := .split 66 0x53b884b57385a875425390434052753285b1b381403143219460324073858154425390434052753240314321324053b884b5738542534052753285b1b3814031432132407385815442534052753240314321324084b5738585b14031432181544253324084b585b14031b32143218154324084b585b14031815484b585b1b15421545310 0 5 (175720693893040) box17606_13_gram43 box17606_13_gram44
private theorem box17606_13_gram42_checked : box17606_13_gram42.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram42_run box17606_13_gram42_left_eq box17606_13_gram42_right_eq box17606_13_gram43_checked box17606_13_gram44_checked

def box17606_13_gram40 : Tree 12 := .split 38 0x954391436352432194604260425340524031432132404253405240314321324042534031432132404253405240314321425032404052403185214321425032406052405282b1425021505310 1 5 (142481401950508) box17606_13_gram41 box17606_13_gram42
private theorem box17606_13_gram40_checked : box17606_13_gram40.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram40_run box17606_13_gram40_left_eq box17606_13_gram40_right_eq box17606_13_gram41_checked box17606_13_gram42_checked

private def box17606_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram39_right.bind (run row17606Orientation.signs 21 0x529692609240943043109043406260424031432194604260403143214260425032406052405242502150))).map Grid.toRows)
private def box17606_13_gram45_run0 : Option (Grid 12) := box17606_13_gram45_run0Rows.map Grid.ofRows
private theorem box17606_13_gram45_run0_eq : (box17606_13_gram39_right.bind (run row17606Orientation.signs 21 0x529692609240943043109043406260424031432194604260403143214260425032406052405242502150)) = box17606_13_gram45_run0 := by decide +kernel

private theorem box17606_13_gram45_run : box17606_13_gram39_right.bind (run row17606Orientation.signs 21 0x529692609240943043109043406260424031432194604260403143214260425032406052405242502150) = box17606_13_gram45_run0 :=
  box17606_13_gram45_run0_eq

def box17606_13_gram45 : Tree 12 := .close 21 0x529692609240943043109043406260424031432194604260403143214260425032406052405242502150
private theorem box17606_13_gram45_checked : box17606_13_gram45.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram45_run (by decide +kernel)

def box17606_13_gram39 : Tree 12 := .split 12 0x40314310403143104031431040314310b154405242512150 0 5 (186800457873884) box17606_13_gram40 box17606_13_gram45
private theorem box17606_13_gram39_checked : box17606_13_gram39.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram39_run box17606_13_gram39_left_eq box17606_13_gram39_right_eq box17606_13_gram40_checked box17606_13_gram45_checked

private def box17606_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram38_right.bind (run row17606Orientation.signs 28 0x425340314321321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310))).map Grid.toRows)
private def box17606_13_gram46_run0 : Option (Grid 12) := box17606_13_gram46_run0Rows.map Grid.ofRows
private theorem box17606_13_gram46_run0_eq : (box17606_13_gram38_right.bind (run row17606Orientation.signs 28 0x425340314321321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310)) = box17606_13_gram46_run0 := by decide +kernel

private theorem box17606_13_gram46_run : box17606_13_gram38_right.bind (run row17606Orientation.signs 28 0x425340314321321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310) = box17606_13_gram46_run0 :=
  box17606_13_gram46_run0_eq

private def box17606_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram46_run0 0 0 0 5 (186800457873884) false).map Grid.toRows)
private def box17606_13_gram46_left : Option (Grid 12) := box17606_13_gram46_leftRows.map Grid.ofRows
private theorem box17606_13_gram46_left_eq : splitChild? row17606Orientation.signs box17606_13_gram46_run0 0 0 0 5 (186800457873884) false = box17606_13_gram46_left := by decide +kernel

private def box17606_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram46_run0 0 0 0 5 (186800457873884) true).map Grid.toRows)
private def box17606_13_gram46_right : Option (Grid 12) := box17606_13_gram46_rightRows.map Grid.ofRows
private theorem box17606_13_gram46_right_eq : splitChild? row17606Orientation.signs box17606_13_gram46_run0 0 0 0 5 (186800457873884) true = box17606_13_gram46_right := by decide +kernel

private def box17606_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram46_left.bind (run row17606Orientation.signs 5 0x42539543605294605310))).map Grid.toRows)
private def box17606_13_gram47_run0 : Option (Grid 12) := box17606_13_gram47_run0Rows.map Grid.ofRows
private theorem box17606_13_gram47_run0_eq : (box17606_13_gram46_left.bind (run row17606Orientation.signs 5 0x42539543605294605310)) = box17606_13_gram47_run0 := by decide +kernel

private theorem box17606_13_gram47_run : box17606_13_gram46_left.bind (run row17606Orientation.signs 5 0x42539543605294605310) = box17606_13_gram47_run0 :=
  box17606_13_gram47_run0_eq

private def box17606_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram47_run0 0 0 1 5 (186800457873884) false).map Grid.toRows)
private def box17606_13_gram47_left : Option (Grid 12) := box17606_13_gram47_leftRows.map Grid.ofRows
private theorem box17606_13_gram47_left_eq : splitChild? row17606Orientation.signs box17606_13_gram47_run0 0 0 1 5 (186800457873884) false = box17606_13_gram47_left := by decide +kernel

private def box17606_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram47_run0 0 0 1 5 (186800457873884) true).map Grid.toRows)
private def box17606_13_gram47_right : Option (Grid 12) := box17606_13_gram47_rightRows.map Grid.ofRows
private theorem box17606_13_gram47_right_eq : splitChild? row17606Orientation.signs box17606_13_gram47_run0 0 0 1 5 (186800457873884) true = box17606_13_gram47_right := by decide +kernel

private def box17606_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram47_left.bind (run row17606Orientation.signs 1 0x4051))).map Grid.toRows)
private def box17606_13_gram48_run0 : Option (Grid 12) := box17606_13_gram48_run0Rows.map Grid.ofRows
private theorem box17606_13_gram48_run0_eq : (box17606_13_gram47_left.bind (run row17606Orientation.signs 1 0x4051)) = box17606_13_gram48_run0 := by decide +kernel

private theorem box17606_13_gram48_run : box17606_13_gram47_left.bind (run row17606Orientation.signs 1 0x4051) = box17606_13_gram48_run0 :=
  box17606_13_gram48_run0_eq

private def box17606_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram48_run0 0 0 0 5 (175720693893040) false).map Grid.toRows)
private def box17606_13_gram48_left : Option (Grid 12) := box17606_13_gram48_leftRows.map Grid.ofRows
private theorem box17606_13_gram48_left_eq : splitChild? row17606Orientation.signs box17606_13_gram48_run0 0 0 0 5 (175720693893040) false = box17606_13_gram48_left := by decide +kernel

private def box17606_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram48_run0 0 0 0 5 (175720693893040) true).map Grid.toRows)
private def box17606_13_gram48_right : Option (Grid 12) := box17606_13_gram48_rightRows.map Grid.ofRows
private theorem box17606_13_gram48_right_eq : splitChild? row17606Orientation.signs box17606_13_gram48_run0 0 0 0 5 (175720693893040) true = box17606_13_gram48_right := by decide +kernel

private def box17606_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram48_left.bind (run row17606Orientation.signs 12 0x529692609250905295609250926590529560926560529560))).map Grid.toRows)
private def box17606_13_gram49_run0 : Option (Grid 12) := box17606_13_gram49_run0Rows.map Grid.ofRows
private theorem box17606_13_gram49_run0_eq : (box17606_13_gram48_left.bind (run row17606Orientation.signs 12 0x529692609250905295609250926590529560926560529560)) = box17606_13_gram49_run0 := by decide +kernel

private theorem box17606_13_gram49_run : box17606_13_gram48_left.bind (run row17606Orientation.signs 12 0x529692609250905295609250926590529560926560529560) = box17606_13_gram49_run0 :=
  box17606_13_gram49_run0_eq

def box17606_13_gram49 : Tree 12 := .close 12 0x529692609250905295609250926590529560926560529560
private theorem box17606_13_gram49_checked : box17606_13_gram49.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram49_run (by decide +kernel)

private def box17606_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram48_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b1b2414321946021505310))).map Grid.toRows)
private def box17606_13_gram50_run0 : Option (Grid 12) := box17606_13_gram50_run0Rows.map Grid.ofRows
private theorem box17606_13_gram50_run0_eq : (box17606_13_gram48_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b1b2414321946021505310)) = box17606_13_gram50_run0 := by decide +kernel

private theorem box17606_13_gram50_run : box17606_13_gram48_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b1b2414321946021505310) = box17606_13_gram50_run0 :=
  box17606_13_gram50_run0_eq

def box17606_13_gram50 : Tree 12 := .close 14 0x5296926092409453425390434062605242b1b2414321946021505310
private theorem box17606_13_gram50_checked : box17606_13_gram50.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram50_run (by decide +kernel)

def box17606_13_gram48 : Tree 12 := .split 1 0x4051 0 5 (175720693893040) box17606_13_gram49 box17606_13_gram50
private theorem box17606_13_gram48_checked : box17606_13_gram48.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram48_run box17606_13_gram48_left_eq box17606_13_gram48_right_eq box17606_13_gram49_checked box17606_13_gram50_checked

private def box17606_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram47_right.bind (run row17606Orientation.signs 15 0x5042426140616140213061204210321061b521b4b1544253405240515310))).map Grid.toRows)
private def box17606_13_gram51_run0 : Option (Grid 12) := box17606_13_gram51_run0Rows.map Grid.ofRows
private theorem box17606_13_gram51_run0_eq : (box17606_13_gram47_right.bind (run row17606Orientation.signs 15 0x5042426140616140213061204210321061b521b4b1544253405240515310)) = box17606_13_gram51_run0 := by decide +kernel

private theorem box17606_13_gram51_run : box17606_13_gram47_right.bind (run row17606Orientation.signs 15 0x5042426140616140213061204210321061b521b4b1544253405240515310) = box17606_13_gram51_run0 :=
  box17606_13_gram51_run0_eq

def box17606_13_gram51 : Tree 12 := .close 15 0x5042426140616140213061204210321061b521b4b1544253405240515310
private theorem box17606_13_gram51_checked : box17606_13_gram51.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram51_run (by decide +kernel)

def box17606_13_gram47 : Tree 12 := .split 5 0x42539543605294605310 1 5 (186800457873884) box17606_13_gram48 box17606_13_gram51
private theorem box17606_13_gram47_checked : box17606_13_gram47.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram47_run box17606_13_gram47_left_eq box17606_13_gram47_right_eq box17606_13_gram48_checked box17606_13_gram51_checked

private def box17606_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram46_right.bind (run row17606Orientation.signs 26 0x642142602160614064206120421021b4406261526042b2414031432121b04260642021b4b0544253406260524031432121505310))).map Grid.toRows)
private def box17606_13_gram52_run0 : Option (Grid 12) := box17606_13_gram52_run0Rows.map Grid.ofRows
private theorem box17606_13_gram52_run0_eq : (box17606_13_gram46_right.bind (run row17606Orientation.signs 26 0x642142602160614064206120421021b4406261526042b2414031432121b04260642021b4b0544253406260524031432121505310)) = box17606_13_gram52_run0 := by decide +kernel

private theorem box17606_13_gram52_run : box17606_13_gram46_right.bind (run row17606Orientation.signs 26 0x642142602160614064206120421021b4406261526042b2414031432121b04260642021b4b0544253406260524031432121505310) = box17606_13_gram52_run0 :=
  box17606_13_gram52_run0_eq

def box17606_13_gram52 : Tree 12 := .close 26 0x642142602160614064206120421021b4406261526042b2414031432121b04260642021b4b0544253406260524031432121505310
private theorem box17606_13_gram52_checked : box17606_13_gram52.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram52_run (by decide +kernel)

def box17606_13_gram46 : Tree 12 := .split 28 0x425340314321321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310 0 5 (186800457873884) box17606_13_gram47 box17606_13_gram52
private theorem box17606_13_gram46_checked : box17606_13_gram46.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram46_run box17606_13_gram46_left_eq box17606_13_gram46_right_eq box17606_13_gram47_checked box17606_13_gram52_checked

def box17606_13_gram38 : Tree 12 := .split 0 0x0 1 5 (164640929912196) box17606_13_gram39 box17606_13_gram46
theorem box17606_13_gram38_checked : box17606_13_gram38.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram38_run box17606_13_gram38_left_eq box17606_13_gram38_right_eq box17606_13_gram39_checked box17606_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
