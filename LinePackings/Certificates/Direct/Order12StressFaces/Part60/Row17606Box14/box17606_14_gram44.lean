module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box14.Bounds

/-! # Gram checks for row 17606 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_14_gram44_run : box17606_14_gram22_right.bind (run row17606Orientation.signs 0 0x0) = box17606_14_gram22_right :=
  run_from_zero row17606Orientation.signs 0 box17606_14_gram22_right

private def box17606_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram22_right 0 0 1 5 (165176446014548) false).map Grid.toRows)
private def box17606_14_gram44_left : Option (Grid 12) := box17606_14_gram44_leftRows.map Grid.ofRows
private theorem box17606_14_gram44_left_eq : splitChild? row17606Orientation.signs box17606_14_gram22_right 0 0 1 5 (165176446014548) false = box17606_14_gram44_left := by decide +kernel

private def box17606_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram22_right 0 0 1 5 (165176446014548) true).map Grid.toRows)
private def box17606_14_gram44_right : Option (Grid 12) := box17606_14_gram44_rightRows.map Grid.ofRows
private theorem box17606_14_gram44_right_eq : splitChild? row17606Orientation.signs box17606_14_gram22_right 0 0 1 5 (165176446014548) true = box17606_14_gram44_right := by decide +kernel

private def box17606_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram44_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150))).map Grid.toRows)
private def box17606_14_gram45_run0 : Option (Grid 12) := box17606_14_gram45_run0Rows.map Grid.ofRows
private theorem box17606_14_gram45_run0_eq : (box17606_14_gram44_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150)) = box17606_14_gram45_run0 := by decide +kernel

private theorem box17606_14_gram45_run : box17606_14_gram44_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150) = box17606_14_gram45_run0 :=
  box17606_14_gram45_run0_eq

private def box17606_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram45_run0 0 0 0 5 (187252933878527) false).map Grid.toRows)
private def box17606_14_gram45_left : Option (Grid 12) := box17606_14_gram45_leftRows.map Grid.ofRows
private theorem box17606_14_gram45_left_eq : splitChild? row17606Orientation.signs box17606_14_gram45_run0 0 0 0 5 (187252933878527) false = box17606_14_gram45_left := by decide +kernel

private def box17606_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram45_run0 0 0 0 5 (187252933878527) true).map Grid.toRows)
private def box17606_14_gram45_right : Option (Grid 12) := box17606_14_gram45_rightRows.map Grid.ofRows
private theorem box17606_14_gram45_right_eq : splitChild? row17606Orientation.signs box17606_14_gram45_run0 0 0 0 5 (187252933878527) true = box17606_14_gram45_right := by decide +kernel

private def box17606_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram45_left.bind (run row17606Orientation.signs 32 0x9543432194604260403143214260324042534031432132404253405240314321324042534052403143213240425340314321324042534031432132408532403143214250324040314321425032406052405282b1425021505310))).map Grid.toRows)
private def box17606_14_gram46_run0 : Option (Grid 12) := box17606_14_gram46_run0Rows.map Grid.ofRows
private theorem box17606_14_gram46_run0_eq : (box17606_14_gram45_left.bind (run row17606Orientation.signs 32 0x9543432194604260403143214260324042534031432132404253405240314321324042534052403143213240425340314321324042534031432132408532403143214250324040314321425032406052405282b1425021505310)) = box17606_14_gram46_run0 := by decide +kernel

private def box17606_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram46_run0.bind (run row17606Orientation.signs 13 0x9543432194604260403143214260324042534031432132404253))).map Grid.toRows)
private def box17606_14_gram46_run32 : Option (Grid 12) := box17606_14_gram46_run32Rows.map Grid.ofRows
private theorem box17606_14_gram46_run32_eq : (box17606_14_gram46_run0.bind (run row17606Orientation.signs 13 0x9543432194604260403143214260324042534031432132404253)) = box17606_14_gram46_run32 := by decide +kernel

private theorem box17606_14_gram46_run : box17606_14_gram45_left.bind (run row17606Orientation.signs 45 0x9543432194604260403143214260324042534031432132404253405240314321324042534052403143213240425340314321324042534031432132408532403143214250324040314321425032406052405282b1425021505310) = box17606_14_gram46_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0x9543432194604260403143214260324042534031432132404253405240314321324042534052403143213240425340314321324042534031432132408532403143214250324040314321425032406052405282b1425021505310 box17606_14_gram46_run0_eq (box17606_14_gram46_run32_eq)

private def box17606_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram46_run32 0 0 1 5 (143099958150569) false).map Grid.toRows)
private def box17606_14_gram46_left : Option (Grid 12) := box17606_14_gram46_leftRows.map Grid.ofRows
private theorem box17606_14_gram46_left_eq : splitChild? row17606Orientation.signs box17606_14_gram46_run32 0 0 1 5 (143099958150569) false = box17606_14_gram46_left := by decide +kernel

private def box17606_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram46_run32 0 0 1 5 (143099958150569) true).map Grid.toRows)
private def box17606_14_gram46_right : Option (Grid 12) := box17606_14_gram46_rightRows.map Grid.ofRows
private theorem box17606_14_gram46_right_eq : splitChild? row17606Orientation.signs box17606_14_gram46_run32 0 0 1 5 (143099958150569) true = box17606_14_gram46_right := by decide +kernel

private def box17606_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram46_left.bind (run row17606Orientation.signs 27 0xa39595607385904375324321946032404253904340314321946032407385425385b14031432142603240b15440514031432121505310))).map Grid.toRows)
private def box17606_14_gram47_run0 : Option (Grid 12) := box17606_14_gram47_run0Rows.map Grid.ofRows
private theorem box17606_14_gram47_run0_eq : (box17606_14_gram46_left.bind (run row17606Orientation.signs 27 0xa39595607385904375324321946032404253904340314321946032407385425385b14031432142603240b15440514031432121505310)) = box17606_14_gram47_run0 := by decide +kernel

private theorem box17606_14_gram47_run : box17606_14_gram46_left.bind (run row17606Orientation.signs 27 0xa39595607385904375324321946032404253904340314321946032407385425385b14031432142603240b15440514031432121505310) = box17606_14_gram47_run0 :=
  box17606_14_gram47_run0_eq

private def box17606_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram47_run0 0 0 0 5 (176214689946537) false).map Grid.toRows)
private def box17606_14_gram47_left : Option (Grid 12) := box17606_14_gram47_leftRows.map Grid.ofRows
private theorem box17606_14_gram47_left_eq : splitChild? row17606Orientation.signs box17606_14_gram47_run0 0 0 0 5 (176214689946537) false = box17606_14_gram47_left := by decide +kernel

private def box17606_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram47_run0 0 0 0 5 (176214689946537) true).map Grid.toRows)
private def box17606_14_gram47_right : Option (Grid 12) := box17606_14_gram47_rightRows.map Grid.ofRows
private theorem box17606_14_gram47_right_eq : splitChild? row17606Orientation.signs box17606_14_gram47_run0 0 0 0 5 (176214689946537) true = box17606_14_gram47_right := by decide +kernel

private def box17606_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram47_left.bind (run row17606Orientation.signs 23 0xa395a375a543753243219560324073a5a395a3857385a8754253a543904360527532403143219560425021505310))).map Grid.toRows)
private def box17606_14_gram48_run0 : Option (Grid 12) := box17606_14_gram48_run0Rows.map Grid.ofRows
private theorem box17606_14_gram48_run0_eq : (box17606_14_gram47_left.bind (run row17606Orientation.signs 23 0xa395a375a543753243219560324073a5a395a3857385a8754253a543904360527532403143219560425021505310)) = box17606_14_gram48_run0 := by decide +kernel

private theorem box17606_14_gram48_run : box17606_14_gram47_left.bind (run row17606Orientation.signs 23 0xa395a375a543753243219560324073a5a395a3857385a8754253a543904360527532403143219560425021505310) = box17606_14_gram48_run0 :=
  box17606_14_gram48_run0_eq

def box17606_14_gram48 : Tree 12 := .close 23 0xa395a375a543753243219560324073a5a395a3857385a8754253a543904360527532403143219560425021505310
private theorem box17606_14_gram48_checked : box17606_14_gram48.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram48_run (by decide +kernel)

private def box17606_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram47_right.bind (run row17606Orientation.signs 32 0xa395a385a87585b48453a543956275325341432192609240324094a784b597a573a5a3957385a3759265975374534253a5439043605275324051403143219560425021505310))).map Grid.toRows)
private def box17606_14_gram49_run0 : Option (Grid 12) := box17606_14_gram49_run0Rows.map Grid.ofRows
private theorem box17606_14_gram49_run0_eq : (box17606_14_gram47_right.bind (run row17606Orientation.signs 32 0xa395a385a87585b48453a543956275325341432192609240324094a784b597a573a5a3957385a3759265975374534253a5439043605275324051403143219560425021505310)) = box17606_14_gram49_run0 := by decide +kernel

private def box17606_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram49_run0.bind (run row17606Orientation.signs 3 0xa395a385a875))).map Grid.toRows)
private def box17606_14_gram49_run32 : Option (Grid 12) := box17606_14_gram49_run32Rows.map Grid.ofRows
private theorem box17606_14_gram49_run32_eq : (box17606_14_gram49_run0.bind (run row17606Orientation.signs 3 0xa395a385a875)) = box17606_14_gram49_run32 := by decide +kernel

private theorem box17606_14_gram49_run : box17606_14_gram47_right.bind (run row17606Orientation.signs 35 0xa395a385a87585b48453a543956275325341432192609240324094a784b597a573a5a3957385a3759265975374534253a5439043605275324051403143219560425021505310) = box17606_14_gram49_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0xa395a385a87585b48453a543956275325341432192609240324094a784b597a573a5a3957385a3759265975374534253a5439043605275324051403143219560425021505310 box17606_14_gram49_run0_eq (box17606_14_gram49_run32_eq)

def box17606_14_gram49 : Tree 12 := .close 35 0xa395a385a87585b48453a543956275325341432192609240324094a784b597a573a5a3957385a3759265975374534253a5439043605275324051403143219560425021505310
private theorem box17606_14_gram49_checked : box17606_14_gram49.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram49_run (by decide +kernel)

def box17606_14_gram47 : Tree 12 := .split 27 0xa39595607385904375324321946032404253904340314321946032407385425385b14031432142603240b15440514031432121505310 0 5 (176214689946537) box17606_14_gram48 box17606_14_gram49
private theorem box17606_14_gram47_checked : box17606_14_gram47.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram47_run box17606_14_gram47_left_eq box17606_14_gram47_right_eq box17606_14_gram48_checked box17606_14_gram49_checked

private def box17606_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram46_right.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b140314321815442534321324084b5738542534052753285b14031432132407385815442534052753240314321324084b573854253405285b140314321b1542154425332405310))).map Grid.toRows)
private def box17606_14_gram50_run0 : Option (Grid 12) := box17606_14_gram50_run0Rows.map Grid.ofRows
private theorem box17606_14_gram50_run0_eq : (box17606_14_gram46_right.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b140314321815442534321324084b5738542534052753285b14031432132407385815442534052753240314321324084b573854253405285b140314321b1542154425332405310)) = box17606_14_gram50_run0 := by decide +kernel

private def box17606_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram50_run0.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b1403143218154))).map Grid.toRows)
private def box17606_14_gram50_run32 : Option (Grid 12) := box17606_14_gram50_run32Rows.map Grid.ofRows
private theorem box17606_14_gram50_run32_eq : (box17606_14_gram50_run0.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b1403143218154)) = box17606_14_gram50_run32 := by decide +kernel

private def box17606_14_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram50_run32.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b140314321324073858154))).map Grid.toRows)
private def box17606_14_gram50_run64 : Option (Grid 12) := box17606_14_gram50_run64Rows.map Grid.ofRows
private theorem box17606_14_gram50_run64_eq : (box17606_14_gram50_run32.bind (run row17606Orientation.signs 32 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b140314321324073858154)) = box17606_14_gram50_run64 := by decide +kernel

private def box17606_14_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram50_run64.bind (run row17606Orientation.signs 2 0x84b57385))).map Grid.toRows)
private def box17606_14_gram50_run96 : Option (Grid 12) := box17606_14_gram50_run96Rows.map Grid.ofRows
private theorem box17606_14_gram50_run96_eq : (box17606_14_gram50_run64.bind (run row17606Orientation.signs 2 0x84b57385)) = box17606_14_gram50_run96 := by decide +kernel

private theorem box17606_14_gram50_run : box17606_14_gram46_right.bind (run row17606Orientation.signs 98 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b140314321815442534321324084b5738542534052753285b14031432132407385815442534052753240314321324084b573854253405285b140314321b1542154425332405310) = box17606_14_gram50_run96 :=
  run_from_eq row17606Orientation.signs 32 66 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b140314321815442534321324084b5738542534052753285b14031432132407385815442534052753240314321324084b573854253405285b140314321b1542154425332405310 box17606_14_gram50_run0_eq (run_from_eq row17606Orientation.signs 32 34 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b1403143218154 box17606_14_gram50_run32_eq (run_from_eq row17606Orientation.signs 32 2 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b140314321324073858154 box17606_14_gram50_run64_eq (box17606_14_gram50_run96_eq)))

private def box17606_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram50_run96 0 0 0 5 (176214689946537) false).map Grid.toRows)
private def box17606_14_gram50_left : Option (Grid 12) := box17606_14_gram50_leftRows.map Grid.ofRows
private theorem box17606_14_gram50_left_eq : splitChild? row17606Orientation.signs box17606_14_gram50_run96 0 0 0 5 (176214689946537) false = box17606_14_gram50_left := by decide +kernel

private def box17606_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram50_run96 0 0 0 5 (176214689946537) true).map Grid.toRows)
private def box17606_14_gram50_right : Option (Grid 12) := box17606_14_gram50_rightRows.map Grid.ofRows
private theorem box17606_14_gram50_right_eq : splitChild? row17606Orientation.signs box17606_14_gram50_run96 0 0 0 5 (176214689946537) true = box17606_14_gram50_right := by decide +kernel

private def box17606_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram50_left.bind (run row17606Orientation.signs 32 0x97a494a3975374537543753232419560946074a943a994a797a573a5a3957385a37585b4975384537453a543905240527532403143219560946092503240a395a3857385a87592654253904360524052753240314321956021505310))).map Grid.toRows)
private def box17606_14_gram51_run0 : Option (Grid 12) := box17606_14_gram51_run0Rows.map Grid.ofRows
private theorem box17606_14_gram51_run0_eq : (box17606_14_gram50_left.bind (run row17606Orientation.signs 32 0x97a494a3975374537543753232419560946074a943a994a797a573a5a3957385a37585b4975384537453a543905240527532403143219560946092503240a395a3857385a87592654253904360524052753240314321956021505310)) = box17606_14_gram51_run0 := by decide +kernel

private def box17606_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram51_run0.bind (run row17606Orientation.signs 14 0x97a494a3975374537543753232419560946074a943a994a797a573a5))).map Grid.toRows)
private def box17606_14_gram51_run32 : Option (Grid 12) := box17606_14_gram51_run32Rows.map Grid.ofRows
private theorem box17606_14_gram51_run32_eq : (box17606_14_gram51_run0.bind (run row17606Orientation.signs 14 0x97a494a3975374537543753232419560946074a943a994a797a573a5)) = box17606_14_gram51_run32 := by decide +kernel

private theorem box17606_14_gram51_run : box17606_14_gram50_left.bind (run row17606Orientation.signs 46 0x97a494a3975374537543753232419560946074a943a994a797a573a5a3957385a37585b4975384537453a543905240527532403143219560946092503240a395a3857385a87592654253904360524052753240314321956021505310) = box17606_14_gram51_run32 :=
  run_from_eq row17606Orientation.signs 32 14 0x97a494a3975374537543753232419560946074a943a994a797a573a5a3957385a37585b4975384537453a543905240527532403143219560946092503240a395a3857385a87592654253904360524052753240314321956021505310 box17606_14_gram51_run0_eq (box17606_14_gram51_run32_eq)

def box17606_14_gram51 : Tree 12 := .close 46 0x97a494a3975374537543753232419560946074a943a994a797a573a5a3957385a37585b4975384537453a543905240527532403143219560946092503240a395a3857385a87592654253904360524052753240314321956021505310
private theorem box17606_14_gram51_checked : box17606_14_gram51.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram51_run (by decide +kernel)

private def box17606_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram50_right.bind (run row17606Orientation.signs 30 0x304143a9a385a87585b4a584845340627532432194606450324084b57385a87585b4a584845342539043406260527532403143219460215032405310))).map Grid.toRows)
private def box17606_14_gram52_run0 : Option (Grid 12) := box17606_14_gram52_run0Rows.map Grid.ofRows
private theorem box17606_14_gram52_run0_eq : (box17606_14_gram50_right.bind (run row17606Orientation.signs 30 0x304143a9a385a87585b4a584845340627532432194606450324084b57385a87585b4a584845342539043406260527532403143219460215032405310)) = box17606_14_gram52_run0 := by decide +kernel

private theorem box17606_14_gram52_run : box17606_14_gram50_right.bind (run row17606Orientation.signs 30 0x304143a9a385a87585b4a584845340627532432194606450324084b57385a87585b4a584845342539043406260527532403143219460215032405310) = box17606_14_gram52_run0 :=
  box17606_14_gram52_run0_eq

def box17606_14_gram52 : Tree 12 := .close 30 0x304143a9a385a87585b4a584845340627532432194606450324084b57385a87585b4a584845342539043406260527532403143219460215032405310
private theorem box17606_14_gram52_checked : box17606_14_gram52.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram52_run (by decide +kernel)

def box17606_14_gram50 : Tree 12 := .split 98 0x84b57385a875425390434052753285b14031432194603240738581544253904340527532403143219460324084b57385425390434052753285b14031432132407385815442534052753240314321324084b5738542534052753285b14031432132407385815442534052753240314321324084b5738542534052753285b140314321815442534321324084b5738542534052753285b14031432132407385815442534052753240314321324084b573854253405285b140314321b1542154425332405310 0 5 (176214689946537) box17606_14_gram51 box17606_14_gram52
private theorem box17606_14_gram50_checked : box17606_14_gram50.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram50_run box17606_14_gram50_left_eq box17606_14_gram50_right_eq box17606_14_gram51_checked box17606_14_gram52_checked

def box17606_14_gram46 : Tree 12 := .split 45 0x9543432194604260403143214260324042534031432132404253405240314321324042534052403143213240425340314321324042534031432132408532403143214250324040314321425032406052405282b1425021505310 1 5 (143099958150569) box17606_14_gram47 box17606_14_gram50
private theorem box17606_14_gram46_checked : box17606_14_gram46.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram46_run box17606_14_gram46_left_eq box17606_14_gram46_right_eq box17606_14_gram47_checked box17606_14_gram50_checked

private def box17606_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram45_right.bind (run row17606Orientation.signs 17 0x52969260924090436042403194604260943043104062403142604250431040656052))).map Grid.toRows)
private def box17606_14_gram53_run0 : Option (Grid 12) := box17606_14_gram53_run0Rows.map Grid.ofRows
private theorem box17606_14_gram53_run0_eq : (box17606_14_gram45_right.bind (run row17606Orientation.signs 17 0x52969260924090436042403194604260943043104062403142604250431040656052)) = box17606_14_gram53_run0 := by decide +kernel

private theorem box17606_14_gram53_run : box17606_14_gram45_right.bind (run row17606Orientation.signs 17 0x52969260924090436042403194604260943043104062403142604250431040656052) = box17606_14_gram53_run0 :=
  box17606_14_gram53_run0_eq

def box17606_14_gram53 : Tree 12 := .close 17 0x52969260924090436042403194604260943043104062403142604250431040656052
private theorem box17606_14_gram53_checked : box17606_14_gram53.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram53_run (by decide +kernel)

def box17606_14_gram45 : Tree 12 := .split 10 0x403143104031431040314310b154405242512150 0 5 (187252933878527) box17606_14_gram46 box17606_14_gram53
private theorem box17606_14_gram45_checked : box17606_14_gram45.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram45_run box17606_14_gram45_left_eq box17606_14_gram45_right_eq box17606_14_gram46_checked box17606_14_gram53_checked

private def box17606_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram44_right.bind (run row17606Orientation.signs 32 0x425343212130321053962154b054425363424321213032105396215442536342403143212130321053962154425363424321213032102154425343212130321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310))).map Grid.toRows)
private def box17606_14_gram54_run0 : Option (Grid 12) := box17606_14_gram54_run0Rows.map Grid.ofRows
private theorem box17606_14_gram54_run0_eq : (box17606_14_gram44_right.bind (run row17606Orientation.signs 32 0x425343212130321053962154b054425363424321213032105396215442536342403143212130321053962154425363424321213032102154425343212130321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310)) = box17606_14_gram54_run0 := by decide +kernel

private def box17606_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram54_run0.bind (run row17606Orientation.signs 24 0x425343212130321053962154b05442536342432121303210539621544253634240314321213032105396215442536342))).map Grid.toRows)
private def box17606_14_gram54_run32 : Option (Grid 12) := box17606_14_gram54_run32Rows.map Grid.ofRows
private theorem box17606_14_gram54_run32_eq : (box17606_14_gram54_run0.bind (run row17606Orientation.signs 24 0x425343212130321053962154b05442536342432121303210539621544253634240314321213032105396215442536342)) = box17606_14_gram54_run32 := by decide +kernel

private theorem box17606_14_gram54_run : box17606_14_gram44_right.bind (run row17606Orientation.signs 56 0x425343212130321053962154b054425363424321213032105396215442536342403143212130321053962154425363424321213032102154425343212130321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310) = box17606_14_gram54_run32 :=
  run_from_eq row17606Orientation.signs 32 24 0x425343212130321053962154b054425363424321213032105396215442536342403143212130321053962154425363424321213032102154425343212130321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310 box17606_14_gram54_run0_eq (box17606_14_gram54_run32_eq)

private def box17606_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram54_run32 0 0 0 5 (187252933878527) false).map Grid.toRows)
private def box17606_14_gram54_left : Option (Grid 12) := box17606_14_gram54_leftRows.map Grid.ofRows
private theorem box17606_14_gram54_left_eq : splitChild? row17606Orientation.signs box17606_14_gram54_run32 0 0 0 5 (187252933878527) false = box17606_14_gram54_left := by decide +kernel

private def box17606_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram54_run32 0 0 0 5 (187252933878527) true).map Grid.toRows)
private def box17606_14_gram54_right : Option (Grid 12) := box17606_14_gram54_rightRows.map Grid.ofRows
private theorem box17606_14_gram54_right_eq : splitChild? row17606Orientation.signs box17606_14_gram54_run32 0 0 0 5 (187252933878527) true = box17606_14_gram54_right := by decide +kernel

private def box17606_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram54_left.bind (run row17606Orientation.signs 23 0x21b4425332105396634243212130321021b442532130321053966342432121303210215442539543605294605310))).map Grid.toRows)
private def box17606_14_gram55_run0 : Option (Grid 12) := box17606_14_gram55_run0Rows.map Grid.ofRows
private theorem box17606_14_gram55_run0_eq : (box17606_14_gram54_left.bind (run row17606Orientation.signs 23 0x21b4425332105396634243212130321021b442532130321053966342432121303210215442539543605294605310)) = box17606_14_gram55_run0 := by decide +kernel

private theorem box17606_14_gram55_run : box17606_14_gram54_left.bind (run row17606Orientation.signs 23 0x21b4425332105396634243212130321021b442532130321053966342432121303210215442539543605294605310) = box17606_14_gram55_run0 :=
  box17606_14_gram55_run0_eq

private def box17606_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram55_run0 0 0 1 5 (187252933878527) false).map Grid.toRows)
private def box17606_14_gram55_left : Option (Grid 12) := box17606_14_gram55_leftRows.map Grid.ofRows
private theorem box17606_14_gram55_left_eq : splitChild? row17606Orientation.signs box17606_14_gram55_run0 0 0 1 5 (187252933878527) false = box17606_14_gram55_left := by decide +kernel

private def box17606_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram55_run0 0 0 1 5 (187252933878527) true).map Grid.toRows)
private def box17606_14_gram55_right : Option (Grid 12) := box17606_14_gram55_rightRows.map Grid.ofRows
private theorem box17606_14_gram55_right_eq : splitChild? row17606Orientation.signs box17606_14_gram55_run0 0 0 1 5 (187252933878527) true = box17606_14_gram55_right := by decide +kernel

private def box17606_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram55_left.bind (run row17606Orientation.signs 4 0x4052b15421544051))).map Grid.toRows)
private def box17606_14_gram56_run0 : Option (Grid 12) := box17606_14_gram56_run0Rows.map Grid.ofRows
private theorem box17606_14_gram56_run0_eq : (box17606_14_gram55_left.bind (run row17606Orientation.signs 4 0x4052b15421544051)) = box17606_14_gram56_run0 := by decide +kernel

private theorem box17606_14_gram56_run : box17606_14_gram55_left.bind (run row17606Orientation.signs 4 0x4052b15421544051) = box17606_14_gram56_run0 :=
  box17606_14_gram56_run0_eq

private def box17606_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram56_run0 0 0 0 5 (176214689946537) false).map Grid.toRows)
private def box17606_14_gram56_left : Option (Grid 12) := box17606_14_gram56_leftRows.map Grid.ofRows
private theorem box17606_14_gram56_left_eq : splitChild? row17606Orientation.signs box17606_14_gram56_run0 0 0 0 5 (176214689946537) false = box17606_14_gram56_left := by decide +kernel

private def box17606_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram56_run0 0 0 0 5 (176214689946537) true).map Grid.toRows)
private def box17606_14_gram56_right : Option (Grid 12) := box17606_14_gram56_rightRows.map Grid.ofRows
private theorem box17606_14_gram56_right_eq : splitChild? row17606Orientation.signs box17606_14_gram56_run0 0 0 0 5 (176214689946537) true = box17606_14_gram56_right := by decide +kernel

private def box17606_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram56_left.bind (run row17606Orientation.signs 15 0x529692609250905295609250926590529560926590529560926560529560))).map Grid.toRows)
private def box17606_14_gram57_run0 : Option (Grid 12) := box17606_14_gram57_run0Rows.map Grid.ofRows
private theorem box17606_14_gram57_run0_eq : (box17606_14_gram56_left.bind (run row17606Orientation.signs 15 0x529692609250905295609250926590529560926590529560926560529560)) = box17606_14_gram57_run0 := by decide +kernel

private theorem box17606_14_gram57_run : box17606_14_gram56_left.bind (run row17606Orientation.signs 15 0x529692609250905295609250926590529560926590529560926560529560) = box17606_14_gram57_run0 :=
  box17606_14_gram57_run0_eq

def box17606_14_gram57 : Tree 12 := .close 15 0x529692609250905295609250926590529560926590529560926560529560
private theorem box17606_14_gram57_checked : box17606_14_gram57.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box17606_14_gram57_run (by decide +kernel)

private def box17606_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram56_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b143219460645021505310))).map Grid.toRows)
private def box17606_14_gram58_run0 : Option (Grid 12) := box17606_14_gram58_run0Rows.map Grid.ofRows
private theorem box17606_14_gram58_run0_eq : (box17606_14_gram56_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b143219460645021505310)) = box17606_14_gram58_run0 := by decide +kernel

private theorem box17606_14_gram58_run : box17606_14_gram56_right.bind (run row17606Orientation.signs 14 0x5296926092409453425390434062605242b143219460645021505310) = box17606_14_gram58_run0 :=
  box17606_14_gram58_run0_eq

def box17606_14_gram58 : Tree 12 := .close 14 0x5296926092409453425390434062605242b143219460645021505310
private theorem box17606_14_gram58_checked : box17606_14_gram58.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram58_run (by decide +kernel)

def box17606_14_gram56 : Tree 12 := .split 4 0x4052b15421544051 0 5 (176214689946537) box17606_14_gram57 box17606_14_gram58
private theorem box17606_14_gram56_checked : box17606_14_gram56.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram56_run box17606_14_gram56_left_eq box17606_14_gram56_right_eq box17606_14_gram57_checked box17606_14_gram58_checked

private def box17606_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram55_right.bind (run row17606Orientation.signs 18 0x5042426140616140213061204210321061b521b4b1544253405240514321213053103210))).map Grid.toRows)
private def box17606_14_gram59_run0 : Option (Grid 12) := box17606_14_gram59_run0Rows.map Grid.ofRows
private theorem box17606_14_gram59_run0_eq : (box17606_14_gram55_right.bind (run row17606Orientation.signs 18 0x5042426140616140213061204210321061b521b4b1544253405240514321213053103210)) = box17606_14_gram59_run0 := by decide +kernel

private theorem box17606_14_gram59_run : box17606_14_gram55_right.bind (run row17606Orientation.signs 18 0x5042426140616140213061204210321061b521b4b1544253405240514321213053103210) = box17606_14_gram59_run0 :=
  box17606_14_gram59_run0_eq

def box17606_14_gram59 : Tree 12 := .close 18 0x5042426140616140213061204210321061b521b4b1544253405240514321213053103210
private theorem box17606_14_gram59_checked : box17606_14_gram59.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram59_run (by decide +kernel)

def box17606_14_gram55 : Tree 12 := .split 23 0x21b4425332105396634243212130321021b442532130321053966342432121303210215442539543605294605310 1 5 (187252933878527) box17606_14_gram56 box17606_14_gram59
private theorem box17606_14_gram55_checked : box17606_14_gram55.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box17606_14_gram55_run box17606_14_gram55_left_eq box17606_14_gram55_right_eq box17606_14_gram56_checked box17606_14_gram59_checked

private def box17606_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_14_gram54_right.bind (run row17606Orientation.signs 30 0x642121b06120421021b4425340626152b142b042b241b0414031432121b0426064203210539621b4b0544253406260526342b0424031432121505310))).map Grid.toRows)
private def box17606_14_gram60_run0 : Option (Grid 12) := box17606_14_gram60_run0Rows.map Grid.ofRows
private theorem box17606_14_gram60_run0_eq : (box17606_14_gram54_right.bind (run row17606Orientation.signs 30 0x642121b06120421021b4425340626152b142b042b241b0414031432121b0426064203210539621b4b0544253406260526342b0424031432121505310)) = box17606_14_gram60_run0 := by decide +kernel

private theorem box17606_14_gram60_run : box17606_14_gram54_right.bind (run row17606Orientation.signs 30 0x642121b06120421021b4425340626152b142b042b241b0414031432121b0426064203210539621b4b0544253406260526342b0424031432121505310) = box17606_14_gram60_run0 :=
  box17606_14_gram60_run0_eq

def box17606_14_gram60 : Tree 12 := .close 30 0x642121b06120421021b4425340626152b142b042b241b0414031432121b0426064203210539621b4b0544253406260526342b0424031432121505310
private theorem box17606_14_gram60_checked : box17606_14_gram60.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box17606_14_gram60_run (by decide +kernel)

def box17606_14_gram54 : Tree 12 := .split 56 0x425343212130321053962154b054425363424321213032105396215442536342403143212130321053962154425363424321213032102154425343212130321053b821544253b32143212130321053b821544253b321432121304310321021544052425121303210b154215421305310 0 5 (187252933878527) box17606_14_gram55 box17606_14_gram60
private theorem box17606_14_gram54_checked : box17606_14_gram54.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram54_run box17606_14_gram54_left_eq box17606_14_gram54_right_eq box17606_14_gram55_checked box17606_14_gram60_checked

def box17606_14_gram44 : Tree 12 := .split 0 0x0 1 5 (165176446014548) box17606_14_gram45 box17606_14_gram54
theorem box17606_14_gram44_checked : box17606_14_gram44.checkToFrom row17606Orientation.signs (fun _ => false) box17606_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box17606_14_gram44_run box17606_14_gram44_left_eq box17606_14_gram44_right_eq box17606_14_gram45_checked box17606_14_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
