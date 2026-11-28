module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

/-! # Gram checks for row 17606 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_15_gram48_run : box17606_15_gram24_right.bind (run row17606Orientation.signs 0 0x0) = box17606_15_gram24_right :=
  run_from_zero row17606Orientation.signs 0 box17606_15_gram24_right

private def box17606_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram24_right 0 0 1 5 (165712614131302) false).map Grid.toRows)
private def box17606_15_gram48_left : Option (Grid 12) := box17606_15_gram48_leftRows.map Grid.ofRows
private theorem box17606_15_gram48_left_eq : splitChild? row17606Orientation.signs box17606_15_gram24_right 0 0 1 5 (165712614131302) false = box17606_15_gram48_left := by decide +kernel

private def box17606_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram24_right 0 0 1 5 (165712614131302) true).map Grid.toRows)
private def box17606_15_gram48_right : Option (Grid 12) := box17606_15_gram48_rightRows.map Grid.ofRows
private theorem box17606_15_gram48_right_eq : splitChild? row17606Orientation.signs box17606_15_gram24_right 0 0 1 5 (165712614131302) true = box17606_15_gram48_right := by decide +kernel

private def box17606_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram48_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150))).map Grid.toRows)
private def box17606_15_gram49_run0 : Option (Grid 12) := box17606_15_gram49_run0Rows.map Grid.ofRows
private theorem box17606_15_gram49_run0_eq : (box17606_15_gram48_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150)) = box17606_15_gram49_run0 := by decide +kernel

private theorem box17606_15_gram49_run : box17606_15_gram48_left.bind (run row17606Orientation.signs 10 0x403143104031431040314310b154405242512150) = box17606_15_gram49_run0 :=
  box17606_15_gram49_run0_eq

private def box17606_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram49_run0 0 0 0 5 (187705735890370) false).map Grid.toRows)
private def box17606_15_gram49_left : Option (Grid 12) := box17606_15_gram49_leftRows.map Grid.ofRows
private theorem box17606_15_gram49_left_eq : splitChild? row17606Orientation.signs box17606_15_gram49_run0 0 0 0 5 (187705735890370) false = box17606_15_gram49_left := by decide +kernel

private def box17606_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram49_run0 0 0 0 5 (187705735890370) true).map Grid.toRows)
private def box17606_15_gram49_right : Option (Grid 12) := box17606_15_gram49_rightRows.map Grid.ofRows
private theorem box17606_15_gram49_right_eq : splitChild? row17606Orientation.signs box17606_15_gram49_run0 0 0 0 5 (187705735890370) true = box17606_15_gram49_right := by decide +kernel

private def box17606_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram49_left.bind (run row17606Orientation.signs 32 0x40314321426042534031432132404253405240314321324042534031432132404253403143213240425340524031432132404253403143213240425340314321425032404031432142503240403185214321425032406052405282b1425021505310))).map Grid.toRows)
private def box17606_15_gram50_run0 : Option (Grid 12) := box17606_15_gram50_run0Rows.map Grid.ofRows
private theorem box17606_15_gram50_run0_eq : (box17606_15_gram49_left.bind (run row17606Orientation.signs 32 0x40314321426042534031432132404253405240314321324042534031432132404253403143213240425340524031432132404253403143213240425340314321425032404031432142503240403185214321425032406052405282b1425021505310)) = box17606_15_gram50_run0 := by decide +kernel

private def box17606_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram50_run0.bind (run row17606Orientation.signs 17 0x40314321426042534031432132404253405240314321324042534031432132404253))).map Grid.toRows)
private def box17606_15_gram50_run32 : Option (Grid 12) := box17606_15_gram50_run32Rows.map Grid.ofRows
private theorem box17606_15_gram50_run32_eq : (box17606_15_gram50_run0.bind (run row17606Orientation.signs 17 0x40314321426042534031432132404253405240314321324042534031432132404253)) = box17606_15_gram50_run32 := by decide +kernel

private theorem box17606_15_gram50_run : box17606_15_gram49_left.bind (run row17606Orientation.signs 49 0x40314321426042534031432132404253405240314321324042534031432132404253403143213240425340524031432132404253403143213240425340314321425032404031432142503240403185214321425032406052405282b1425021505310) = box17606_15_gram50_run32 :=
  run_from_eq row17606Orientation.signs 32 17 0x40314321426042534031432132404253405240314321324042534031432132404253403143213240425340524031432132404253403143213240425340314321425032404031432142503240403185214321425032406052405282b1425021505310 box17606_15_gram50_run0_eq (box17606_15_gram50_run32_eq)

private def box17606_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram50_run32 0 0 1 5 (143719492372233) false).map Grid.toRows)
private def box17606_15_gram50_left : Option (Grid 12) := box17606_15_gram50_leftRows.map Grid.ofRows
private theorem box17606_15_gram50_left_eq : splitChild? row17606Orientation.signs box17606_15_gram50_run32 0 0 1 5 (143719492372233) false = box17606_15_gram50_left := by decide +kernel

private def box17606_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram50_run32 0 0 1 5 (143719492372233) true).map Grid.toRows)
private def box17606_15_gram50_right : Option (Grid 12) := box17606_15_gram50_rightRows.map Grid.ofRows
private theorem box17606_15_gram50_right_eq : splitChild? row17606Orientation.signs box17606_15_gram50_run32 0 0 1 5 (143719492372233) true = box17606_15_gram50_right := by decide +kernel

private def box17606_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram50_left.bind (run row17606Orientation.signs 32 0xa3957385a375904375324031432195609460738542539043753243219460324073854253904375324031432194603240738542539043753240314321324042534031432132407385425385b14031432142603240b154954340514031432194604260215032405310))).map Grid.toRows)
private def box17606_15_gram51_run0 : Option (Grid 12) := box17606_15_gram51_run0Rows.map Grid.ofRows
private theorem box17606_15_gram51_run0_eq : (box17606_15_gram50_left.bind (run row17606Orientation.signs 32 0xa3957385a375904375324031432195609460738542539043753243219460324073854253904375324031432194603240738542539043753240314321324042534031432132407385425385b14031432142603240b154954340514031432194604260215032405310)) = box17606_15_gram51_run0 := by decide +kernel

private def box17606_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram51_run0.bind (run row17606Orientation.signs 20 0xa3957385a37590437532403143219560946073854253904375324321946032407385425390437532))).map Grid.toRows)
private def box17606_15_gram51_run32 : Option (Grid 12) := box17606_15_gram51_run32Rows.map Grid.ofRows
private theorem box17606_15_gram51_run32_eq : (box17606_15_gram51_run0.bind (run row17606Orientation.signs 20 0xa3957385a37590437532403143219560946073854253904375324321946032407385425390437532)) = box17606_15_gram51_run32 := by decide +kernel

private theorem box17606_15_gram51_run : box17606_15_gram50_left.bind (run row17606Orientation.signs 52 0xa3957385a375904375324031432195609460738542539043753243219460324073854253904375324031432194603240738542539043753240314321324042534031432132407385425385b14031432142603240b154954340514031432194604260215032405310) = box17606_15_gram51_run32 :=
  run_from_eq row17606Orientation.signs 32 20 0xa3957385a375904375324031432195609460738542539043753243219460324073854253904375324031432194603240738542539043753240314321324042534031432132407385425385b14031432142603240b154954340514031432194604260215032405310 box17606_15_gram51_run0_eq (box17606_15_gram51_run32_eq)

private def box17606_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram51_run32 0 0 0 5 (176709175010836) false).map Grid.toRows)
private def box17606_15_gram51_left : Option (Grid 12) := box17606_15_gram51_leftRows.map Grid.ofRows
private theorem box17606_15_gram51_left_eq : splitChild? row17606Orientation.signs box17606_15_gram51_run32 0 0 0 5 (176709175010836) false = box17606_15_gram51_left := by decide +kernel

private def box17606_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram51_run32 0 0 0 5 (176709175010836) true).map Grid.toRows)
private def box17606_15_gram51_right : Option (Grid 12) := box17606_15_gram51_rightRows.map Grid.ofRows
private theorem box17606_15_gram51_right_eq : splitChild? row17606Orientation.signs box17606_15_gram51_run32 0 0 0 5 (176709175010836) true = box17606_15_gram51_right := by decide +kernel

private def box17606_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram51_left.bind (run row17606Orientation.signs 32 0x53a75397958797a573a5a395738598539753a543753243219560324073a5a395a3857385a8754253a54390436052753240314321956094604250215032405310))).map Grid.toRows)
private def box17606_15_gram52_run0 : Option (Grid 12) := box17606_15_gram52_run0Rows.map Grid.ofRows
private theorem box17606_15_gram52_run0_eq : (box17606_15_gram51_left.bind (run row17606Orientation.signs 32 0x53a75397958797a573a5a395738598539753a543753243219560324073a5a395a3857385a8754253a54390436052753240314321956094604250215032405310)) = box17606_15_gram52_run0 := by decide +kernel

private theorem box17606_15_gram52_run : box17606_15_gram51_left.bind (run row17606Orientation.signs 32 0x53a75397958797a573a5a395738598539753a543753243219560324073a5a395a3857385a8754253a54390436052753240314321956094604250215032405310) = box17606_15_gram52_run0 :=
  box17606_15_gram52_run0_eq

def box17606_15_gram52 : Tree 12 := .close 32 0x53a75397958797a573a5a395738598539753a543753243219560324073a5a395a3857385a8754253a54390436052753240314321956094604250215032405310
private theorem box17606_15_gram52_checked : box17606_15_gram52.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram52_run (by decide +kernel)

private def box17606_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram51_right.bind (run row17606Orientation.signs 12 0x529692609240945342539043605240514031432121505310))).map Grid.toRows)
private def box17606_15_gram53_run0 : Option (Grid 12) := box17606_15_gram53_run0Rows.map Grid.ofRows
private theorem box17606_15_gram53_run0_eq : (box17606_15_gram51_right.bind (run row17606Orientation.signs 12 0x529692609240945342539043605240514031432121505310)) = box17606_15_gram53_run0 := by decide +kernel

private theorem box17606_15_gram53_run : box17606_15_gram51_right.bind (run row17606Orientation.signs 12 0x529692609240945342539043605240514031432121505310) = box17606_15_gram53_run0 :=
  box17606_15_gram53_run0_eq

def box17606_15_gram53 : Tree 12 := .close 12 0x529692609240945342539043605240514031432121505310
private theorem box17606_15_gram53_checked : box17606_15_gram53.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram53_run (by decide +kernel)

def box17606_15_gram51 : Tree 12 := .split 52 0xa3957385a375904375324031432195609460738542539043753243219460324073854253904375324031432194603240738542539043753240314321324042534031432132407385425385b14031432142603240b154954340514031432194604260215032405310 0 5 (176709175010836) box17606_15_gram52 box17606_15_gram53
private theorem box17606_15_gram51_checked : box17606_15_gram51.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram51_run box17606_15_gram51_left_eq box17606_15_gram51_right_eq box17606_15_gram52_checked box17606_15_gram53_checked

private def box17606_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram50_right.bind (run row17606Orientation.signs 32 0x84b57385753285b1403143218154425384b57385753285b18154324084b573858642753285b182b1403173858154432184b585b181548453825384b585b1815484b585b1b15421544253954361524321946032405310))).map Grid.toRows)
private def box17606_15_gram54_run0 : Option (Grid 12) := box17606_15_gram54_run0Rows.map Grid.ofRows
private theorem box17606_15_gram54_run0_eq : (box17606_15_gram50_right.bind (run row17606Orientation.signs 32 0x84b57385753285b1403143218154425384b57385753285b18154324084b573858642753285b182b1403173858154432184b585b181548453825384b585b1815484b585b1b15421544253954361524321946032405310)) = box17606_15_gram54_run0 := by decide +kernel

private def box17606_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram54_run0.bind (run row17606Orientation.signs 11 0x84b57385753285b1403143218154425384b573857532))).map Grid.toRows)
private def box17606_15_gram54_run32 : Option (Grid 12) := box17606_15_gram54_run32Rows.map Grid.ofRows
private theorem box17606_15_gram54_run32_eq : (box17606_15_gram54_run0.bind (run row17606Orientation.signs 11 0x84b57385753285b1403143218154425384b573857532)) = box17606_15_gram54_run32 := by decide +kernel

private theorem box17606_15_gram54_run : box17606_15_gram50_right.bind (run row17606Orientation.signs 43 0x84b57385753285b1403143218154425384b57385753285b18154324084b573858642753285b182b1403173858154432184b585b181548453825384b585b1815484b585b1b15421544253954361524321946032405310) = box17606_15_gram54_run32 :=
  run_from_eq row17606Orientation.signs 32 11 0x84b57385753285b1403143218154425384b57385753285b18154324084b573858642753285b182b1403173858154432184b585b181548453825384b585b1815484b585b1b15421544253954361524321946032405310 box17606_15_gram54_run0_eq (box17606_15_gram54_run32_eq)

private def box17606_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram54_run32 0 0 1 5 (154716053251767) false).map Grid.toRows)
private def box17606_15_gram54_left : Option (Grid 12) := box17606_15_gram54_leftRows.map Grid.ofRows
private theorem box17606_15_gram54_left_eq : splitChild? row17606Orientation.signs box17606_15_gram54_run32 0 0 1 5 (154716053251767) false = box17606_15_gram54_left := by decide +kernel

private def box17606_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram54_run32 0 0 1 5 (154716053251767) true).map Grid.toRows)
private def box17606_15_gram54_right : Option (Grid 12) := box17606_15_gram54_rightRows.map Grid.ofRows
private theorem box17606_15_gram54_right_eq : splitChild? row17606Orientation.signs box17606_15_gram54_run32 0 0 1 5 (154716053251767) true = box17606_15_gram54_right := by decide +kernel

private def box17606_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram54_left.bind (run row17606Orientation.signs 32 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031b32143219460324084b57385a875815442539043753286b185b140314321324084b561b57385b15481544253b6426142753285b1405140314321215032405310))).map Grid.toRows)
private def box17606_15_gram55_run0 : Option (Grid 12) := box17606_15_gram55_run0Rows.map Grid.ofRows
private theorem box17606_15_gram55_run0_eq : (box17606_15_gram54_left.bind (run row17606Orientation.signs 32 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031b32143219460324084b57385a875815442539043753286b185b140314321324084b561b57385b15481544253b6426142753285b1405140314321215032405310)) = box17606_15_gram55_run0 := by decide +kernel

private def box17606_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram55_run0.bind (run row17606Orientation.signs 32 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031))).map Grid.toRows)
private def box17606_15_gram55_run32 : Option (Grid 12) := box17606_15_gram55_run32Rows.map Grid.ofRows
private theorem box17606_15_gram55_run32_eq : (box17606_15_gram55_run0.bind (run row17606Orientation.signs 32 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031)) = box17606_15_gram55_run32 := by decide +kernel

private def box17606_15_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram55_run32.bind (run row17606Orientation.signs 16 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a9))).map Grid.toRows)
private def box17606_15_gram55_run64 : Option (Grid 12) := box17606_15_gram55_run64Rows.map Grid.ofRows
private theorem box17606_15_gram55_run64_eq : (box17606_15_gram55_run32.bind (run row17606Orientation.signs 16 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a9)) = box17606_15_gram55_run64 := by decide +kernel

private theorem box17606_15_gram55_run : box17606_15_gram54_left.bind (run row17606Orientation.signs 80 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031b32143219460324084b57385a875815442539043753286b185b140314321324084b561b57385b15481544253b6426142753285b1405140314321215032405310) = box17606_15_gram55_run64 :=
  run_from_eq row17606Orientation.signs 32 48 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031b32143219460324084b57385a875815442539043753286b185b140314321324084b561b57385b15481544253b6426142753285b1405140314321215032405310 box17606_15_gram55_run0_eq (run_from_eq row17606Orientation.signs 32 16 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031 box17606_15_gram55_run32_eq (box17606_15_gram55_run64_eq))

def box17606_15_gram55 : Tree 12 := .close 80 0x613063a9a685a385a875a5846193a85386436342753285b184514321324063a943a953b884b5a395a3857385a87591a4a684a5848154753285b1b38184514031432195609460324084b57385a185a875a584815442539043753285b184514031b32143219460324084b57385a875815442539043753286b185b140314321324084b561b57385b15481544253b6426142753285b1405140314321215032405310
private theorem box17606_15_gram55_checked : box17606_15_gram55.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram55_run (by decide +kernel)

private def box17606_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram54_right.bind (run row17606Orientation.signs 32 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a5848154753284b19560946084b57385a87581549043753286b185b1845143219460324084b561b57385b1548154215486534253b64263426142753285b18451405132405310))).map Grid.toRows)
private def box17606_15_gram56_run0 : Option (Grid 12) := box17606_15_gram56_run0Rows.map Grid.ofRows
private theorem box17606_15_gram56_run0_eq : (box17606_15_gram54_right.bind (run row17606Orientation.signs 32 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a5848154753284b19560946084b57385a87581549043753286b185b1845143219460324084b561b57385b1548154215486534253b64263426142753285b18451405132405310)) = box17606_15_gram56_run0 := by decide +kernel

private def box17606_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram56_run0.bind (run row17606Orientation.signs 32 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a58481547532))).map Grid.toRows)
private def box17606_15_gram56_run32 : Option (Grid 12) := box17606_15_gram56_run32Rows.map Grid.ofRows
private theorem box17606_15_gram56_run32_eq : (box17606_15_gram56_run0.bind (run row17606Orientation.signs 32 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a58481547532)) = box17606_15_gram56_run32 := by decide +kernel

private theorem box17606_15_gram56_run : box17606_15_gram54_right.bind (run row17606Orientation.signs 64 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a5848154753284b19560946084b57385a87581549043753286b185b1845143219460324084b561b57385b1548154215486534253b64263426142753285b18451405132405310) = box17606_15_gram56_run32 :=
  run_from_eq row17606Orientation.signs 32 32 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a5848154753284b19560946084b57385a87581549043753286b185b1845143219460324084b561b57385b1548154215486534253b64263426142753285b18451405132405310 box17606_15_gram56_run0_eq (box17606_15_gram56_run32_eq)

def box17606_15_gram56 : Tree 12 := .close 64 0xa096a086a685a87585b4a584a693a853864363526052753284b185415341a04150414031324063a943a984b5a395a3857385a185a87585b4a684a5848154753284b19560946084b57385a87581549043753286b185b1845143219460324084b561b57385b1548154215486534253b64263426142753285b18451405132405310
private theorem box17606_15_gram56_checked : box17606_15_gram56.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram56_run (by decide +kernel)

def box17606_15_gram54 : Tree 12 := .split 43 0x84b57385753285b1403143218154425384b57385753285b18154324084b573858642753285b182b1403173858154432184b585b181548453825384b585b1815484b585b1b15421544253954361524321946032405310 1 5 (154716053251767) box17606_15_gram55 box17606_15_gram56
private theorem box17606_15_gram54_checked : box17606_15_gram54.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram54_run box17606_15_gram54_left_eq box17606_15_gram54_right_eq box17606_15_gram55_checked box17606_15_gram56_checked

def box17606_15_gram50 : Tree 12 := .split 49 0x40314321426042534031432132404253405240314321324042534031432132404253403143213240425340524031432132404253403143213240425340314321425032404031432142503240403185214321425032406052405282b1425021505310 1 5 (143719492372233) box17606_15_gram51 box17606_15_gram54
private theorem box17606_15_gram50_checked : box17606_15_gram50.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram50_run box17606_15_gram50_left_eq box17606_15_gram50_right_eq box17606_15_gram51_checked box17606_15_gram54_checked

private def box17606_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram49_right.bind (run row17606Orientation.signs 28 0x5296926092409043406260424031432121b0946042603240943064204310b0544062b042b041403143214260425032406052405242512150))).map Grid.toRows)
private def box17606_15_gram57_run0 : Option (Grid 12) := box17606_15_gram57_run0Rows.map Grid.ofRows
private theorem box17606_15_gram57_run0_eq : (box17606_15_gram49_right.bind (run row17606Orientation.signs 28 0x5296926092409043406260424031432121b0946042603240943064204310b0544062b042b041403143214260425032406052405242512150)) = box17606_15_gram57_run0 := by decide +kernel

private theorem box17606_15_gram57_run : box17606_15_gram49_right.bind (run row17606Orientation.signs 28 0x5296926092409043406260424031432121b0946042603240943064204310b0544062b042b041403143214260425032406052405242512150) = box17606_15_gram57_run0 :=
  box17606_15_gram57_run0_eq

def box17606_15_gram57 : Tree 12 := .close 28 0x5296926092409043406260424031432121b0946042603240943064204310b0544062b042b041403143214260425032406052405242512150
private theorem box17606_15_gram57_checked : box17606_15_gram57.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram57_run (by decide +kernel)

def box17606_15_gram49 : Tree 12 := .split 10 0x403143104031431040314310b154405242512150 0 5 (187705735890370) box17606_15_gram50 box17606_15_gram57
private theorem box17606_15_gram49_checked : box17606_15_gram49.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram49_run box17606_15_gram49_left_eq box17606_15_gram49_right_eq box17606_15_gram50_checked box17606_15_gram57_checked

private def box17606_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram48_right.bind (run row17606Orientation.signs 32 0x4253432121303210215442534321213032102154425343212130321053b821544253b3214321213032102130431032102154425121303210b1542154405221305310))).map Grid.toRows)
private def box17606_15_gram58_run0 : Option (Grid 12) := box17606_15_gram58_run0Rows.map Grid.ofRows
private theorem box17606_15_gram58_run0_eq : (box17606_15_gram48_right.bind (run row17606Orientation.signs 32 0x4253432121303210215442534321213032102154425343212130321053b821544253b3214321213032102130431032102154425121303210b1542154405221305310)) = box17606_15_gram58_run0 := by decide +kernel

private def box17606_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram58_run0.bind (run row17606Orientation.signs 1 0x4253))).map Grid.toRows)
private def box17606_15_gram58_run32 : Option (Grid 12) := box17606_15_gram58_run32Rows.map Grid.ofRows
private theorem box17606_15_gram58_run32_eq : (box17606_15_gram58_run0.bind (run row17606Orientation.signs 1 0x4253)) = box17606_15_gram58_run32 := by decide +kernel

private theorem box17606_15_gram58_run : box17606_15_gram48_right.bind (run row17606Orientation.signs 33 0x4253432121303210215442534321213032102154425343212130321053b821544253b3214321213032102130431032102154425121303210b1542154405221305310) = box17606_15_gram58_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x4253432121303210215442534321213032102154425343212130321053b821544253b3214321213032102130431032102154425121303210b1542154405221305310 box17606_15_gram58_run0_eq (box17606_15_gram58_run32_eq)

private def box17606_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram58_run32 0 0 0 5 (187705735890370) false).map Grid.toRows)
private def box17606_15_gram58_left : Option (Grid 12) := box17606_15_gram58_leftRows.map Grid.ofRows
private theorem box17606_15_gram58_left_eq : splitChild? row17606Orientation.signs box17606_15_gram58_run32 0 0 0 5 (187705735890370) false = box17606_15_gram58_left := by decide +kernel

private def box17606_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram58_run32 0 0 0 5 (187705735890370) true).map Grid.toRows)
private def box17606_15_gram58_right : Option (Grid 12) := box17606_15_gram58_rightRows.map Grid.ofRows
private theorem box17606_15_gram58_right_eq : splitChild? row17606Orientation.signs box17606_15_gram58_run32 0 0 0 5 (187705735890370) true = box17606_15_gram58_right := by decide +kernel

private def box17606_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram58_left.bind (run row17606Orientation.signs 7 0x2154425395439460605240315310))).map Grid.toRows)
private def box17606_15_gram59_run0 : Option (Grid 12) := box17606_15_gram59_run0Rows.map Grid.ofRows
private theorem box17606_15_gram59_run0_eq : (box17606_15_gram58_left.bind (run row17606Orientation.signs 7 0x2154425395439460605240315310)) = box17606_15_gram59_run0 := by decide +kernel

private theorem box17606_15_gram59_run : box17606_15_gram58_left.bind (run row17606Orientation.signs 7 0x2154425395439460605240315310) = box17606_15_gram59_run0 :=
  box17606_15_gram59_run0_eq

private def box17606_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram59_run0 0 0 1 5 (187705735890370) false).map Grid.toRows)
private def box17606_15_gram59_left : Option (Grid 12) := box17606_15_gram59_leftRows.map Grid.ofRows
private theorem box17606_15_gram59_left_eq : splitChild? row17606Orientation.signs box17606_15_gram59_run0 0 0 1 5 (187705735890370) false = box17606_15_gram59_left := by decide +kernel

private def box17606_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram59_run0 0 0 1 5 (187705735890370) true).map Grid.toRows)
private def box17606_15_gram59_right : Option (Grid 12) := box17606_15_gram59_rightRows.map Grid.ofRows
private theorem box17606_15_gram59_right_eq : splitChild? row17606Orientation.signs box17606_15_gram59_run0 0 0 1 5 (187705735890370) true = box17606_15_gram59_right := by decide +kernel

private def box17606_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram59_left.bind (run row17606Orientation.signs 4 0x9460215440524051))).map Grid.toRows)
private def box17606_15_gram60_run0 : Option (Grid 12) := box17606_15_gram60_run0Rows.map Grid.ofRows
private theorem box17606_15_gram60_run0_eq : (box17606_15_gram59_left.bind (run row17606Orientation.signs 4 0x9460215440524051)) = box17606_15_gram60_run0 := by decide +kernel

private theorem box17606_15_gram60_run : box17606_15_gram59_left.bind (run row17606Orientation.signs 4 0x9460215440524051) = box17606_15_gram60_run0 :=
  box17606_15_gram60_run0_eq

private def box17606_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram60_run0 0 0 0 5 (176709175010836) false).map Grid.toRows)
private def box17606_15_gram60_left : Option (Grid 12) := box17606_15_gram60_leftRows.map Grid.ofRows
private theorem box17606_15_gram60_left_eq : splitChild? row17606Orientation.signs box17606_15_gram60_run0 0 0 0 5 (176709175010836) false = box17606_15_gram60_left := by decide +kernel

private def box17606_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram60_run0 0 0 0 5 (176709175010836) true).map Grid.toRows)
private def box17606_15_gram60_right : Option (Grid 12) := box17606_15_gram60_rightRows.map Grid.ofRows
private theorem box17606_15_gram60_right_eq : splitChild? row17606Orientation.signs box17606_15_gram60_run0 0 0 0 5 (176709175010836) true = box17606_15_gram60_right := by decide +kernel

private def box17606_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram60_left.bind (run row17606Orientation.signs 26 0x52969260925090529560925092659052956092659253905295609240324092659453425390436052405240514321956021505310))).map Grid.toRows)
private def box17606_15_gram61_run0 : Option (Grid 12) := box17606_15_gram61_run0Rows.map Grid.ofRows
private theorem box17606_15_gram61_run0_eq : (box17606_15_gram60_left.bind (run row17606Orientation.signs 26 0x52969260925090529560925092659052956092659253905295609240324092659453425390436052405240514321956021505310)) = box17606_15_gram61_run0 := by decide +kernel

private theorem box17606_15_gram61_run : box17606_15_gram60_left.bind (run row17606Orientation.signs 26 0x52969260925090529560925092659052956092659253905295609240324092659453425390436052405240514321956021505310) = box17606_15_gram61_run0 :=
  box17606_15_gram61_run0_eq

def box17606_15_gram61 : Tree 12 := .close 26 0x52969260925090529560925092659052956092659253905295609240324092659453425390436052405240514321956021505310
private theorem box17606_15_gram61_checked : box17606_15_gram61.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram61_run (by decide +kernel)

private def box17606_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram60_right.bind (run row17606Orientation.signs 18 0x529692609240945342539043406240614321946061203210215442536052615021505310))).map Grid.toRows)
private def box17606_15_gram62_run0 : Option (Grid 12) := box17606_15_gram62_run0Rows.map Grid.ofRows
private theorem box17606_15_gram62_run0_eq : (box17606_15_gram60_right.bind (run row17606Orientation.signs 18 0x529692609240945342539043406240614321946061203210215442536052615021505310)) = box17606_15_gram62_run0 := by decide +kernel

private theorem box17606_15_gram62_run : box17606_15_gram60_right.bind (run row17606Orientation.signs 18 0x529692609240945342539043406240614321946061203210215442536052615021505310) = box17606_15_gram62_run0 :=
  box17606_15_gram62_run0_eq

def box17606_15_gram62 : Tree 12 := .close 18 0x529692609240945342539043406240614321946061203210215442536052615021505310
private theorem box17606_15_gram62_checked : box17606_15_gram62.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram62_run (by decide +kernel)

def box17606_15_gram60 : Tree 12 := .split 4 0x9460215440524051 0 5 (176709175010836) box17606_15_gram61 box17606_15_gram62
private theorem box17606_15_gram60_checked : box17606_15_gram60.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram60_run box17606_15_gram60_left_eq box17606_15_gram60_right_eq box17606_15_gram61_checked box17606_15_gram62_checked

private def box17606_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram59_right.bind (run row17606Orientation.signs 22 0x53105396506263426042426140614321614021306120321021b4b15442534052405143216150213053103210))).map Grid.toRows)
private def box17606_15_gram63_run0 : Option (Grid 12) := box17606_15_gram63_run0Rows.map Grid.ofRows
private theorem box17606_15_gram63_run0_eq : (box17606_15_gram59_right.bind (run row17606Orientation.signs 22 0x53105396506263426042426140614321614021306120321021b4b15442534052405143216150213053103210)) = box17606_15_gram63_run0 := by decide +kernel

private theorem box17606_15_gram63_run : box17606_15_gram59_right.bind (run row17606Orientation.signs 22 0x53105396506263426042426140614321614021306120321021b4b15442534052405143216150213053103210) = box17606_15_gram63_run0 :=
  box17606_15_gram63_run0_eq

def box17606_15_gram63 : Tree 12 := .close 22 0x53105396506263426042426140614321614021306120321021b4b15442534052405143216150213053103210
private theorem box17606_15_gram63_checked : box17606_15_gram63.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram63_run (by decide +kernel)

def box17606_15_gram59 : Tree 12 := .split 7 0x2154425395439460605240315310 1 5 (187705735890370) box17606_15_gram60 box17606_15_gram63
private theorem box17606_15_gram59_checked : box17606_15_gram59.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram59_run box17606_15_gram59_left_eq box17606_15_gram59_right_eq box17606_15_gram60_checked box17606_15_gram63_checked

private def box17606_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram58_right.bind (run row17606Orientation.signs 26 0x504242614061216061406120421021b4406261526042b2414031432121b0426064202154b0544253406260524031432121505310))).map Grid.toRows)
private def box17606_15_gram64_run0 : Option (Grid 12) := box17606_15_gram64_run0Rows.map Grid.ofRows
private theorem box17606_15_gram64_run0_eq : (box17606_15_gram58_right.bind (run row17606Orientation.signs 26 0x504242614061216061406120421021b4406261526042b2414031432121b0426064202154b0544253406260524031432121505310)) = box17606_15_gram64_run0 := by decide +kernel

private theorem box17606_15_gram64_run : box17606_15_gram58_right.bind (run row17606Orientation.signs 26 0x504242614061216061406120421021b4406261526042b2414031432121b0426064202154b0544253406260524031432121505310) = box17606_15_gram64_run0 :=
  box17606_15_gram64_run0_eq

def box17606_15_gram64 : Tree 12 := .close 26 0x504242614061216061406120421021b4406261526042b2414031432121b0426064202154b0544253406260524031432121505310
private theorem box17606_15_gram64_checked : box17606_15_gram64.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram64_run (by decide +kernel)

def box17606_15_gram58 : Tree 12 := .split 33 0x4253432121303210215442534321213032102154425343212130321053b821544253b3214321213032102130431032102154425121303210b1542154405221305310 0 5 (187705735890370) box17606_15_gram59 box17606_15_gram64
private theorem box17606_15_gram58_checked : box17606_15_gram58.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram58_run box17606_15_gram58_left_eq box17606_15_gram58_right_eq box17606_15_gram59_checked box17606_15_gram64_checked

def box17606_15_gram48 : Tree 12 := .split 0 0x0 1 5 (165712614131302) box17606_15_gram49 box17606_15_gram58
theorem box17606_15_gram48_checked : box17606_15_gram48.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram48_run box17606_15_gram48_left_eq box17606_15_gram48_right_eq box17606_15_gram49_checked box17606_15_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
