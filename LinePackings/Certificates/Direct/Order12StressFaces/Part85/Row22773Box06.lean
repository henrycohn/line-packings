module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22773_6_start : Option (Grid 12) := box22773_6_startRows.map Grid.ofRows
private theorem box22773_6_start_eq : (some (angleStart row22773Pattern row22773Cuts (206373934487043, 206743370393976))) = box22773_6_start := by decide +kernel

private def box22773_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_start.bind (run row22773Orientation.signs 30 0xb17521537532b78153715031213032102153843021303210b3a57385215353718051502121303210ba85738521538571537173516490439021303210))).map Grid.toRows)
private def box22773_6_gram0_run0 : Option (Grid 12) := box22773_6_gram0_run0Rows.map Grid.ofRows
private theorem box22773_6_gram0_run0_eq : (box22773_6_start.bind (run row22773Orientation.signs 30 0xb17521537532b78153715031213032102153843021303210b3a57385215353718051502121303210ba85738521538571537173516490439021303210)) = box22773_6_gram0_run0 := by decide +kernel

private theorem box22773_6_gram0_run : box22773_6_start.bind (run row22773Orientation.signs 30 0xb17521537532b78153715031213032102153843021303210b3a57385215353718051502121303210ba85738521538571537173516490439021303210) = box22773_6_gram0_run0 :=
  box22773_6_gram0_run0_eq

private def box22773_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram0_run0 0 0 4 8 (-113291593177482) false).map Grid.toRows)
private def box22773_6_gram0_left : Option (Grid 12) := box22773_6_gram0_leftRows.map Grid.ofRows
private theorem box22773_6_gram0_left_eq : splitChild? row22773Orientation.signs box22773_6_gram0_run0 0 0 4 8 (-113291593177482) false = box22773_6_gram0_left := by decide +kernel

private def box22773_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram0_run0 0 0 4 8 (-113291593177482) true).map Grid.toRows)
private def box22773_6_gram0_right : Option (Grid 12) := box22773_6_gram0_rightRows.map Grid.ofRows
private theorem box22773_6_gram0_right_eq : splitChild? row22773Orientation.signs box22773_6_gram0_run0 0 0 4 8 (-113291593177482) true = box22773_6_gram0_right := by decide +kernel

private def box22773_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram0_left.bind (run row22773Orientation.signs 28 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b17591842153753284b1b781b48121303210b4a8b17521537532b78121303210))).map Grid.toRows)
private def box22773_6_gram1_run0 : Option (Grid 12) := box22773_6_gram1_run0Rows.map Grid.ofRows
private theorem box22773_6_gram1_run0_eq : (box22773_6_gram0_left.bind (run row22773Orientation.signs 28 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b17591842153753284b1b781b48121303210b4a8b17521537532b78121303210)) = box22773_6_gram1_run0 := by decide +kernel

private theorem box22773_6_gram1_run : box22773_6_gram0_left.bind (run row22773Orientation.signs 28 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b17591842153753284b1b781b48121303210b4a8b17521537532b78121303210) = box22773_6_gram1_run0 :=
  box22773_6_gram1_run0_eq

def box22773_6_gram1 : Tree 12 := .close 28 0x312021b5b264b4a84287b29692a384b18271b9413210b4a8b17591842153753284b1b781b48121303210b4a8b17521537532b78121303210
private theorem box22773_6_gram1_checked : box22773_6_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_6_gram1_run (by decide +kernel)

private def box22773_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram0_right.bind (run row22773Orientation.signs 17 0xb05243a2b251a05121303210a1752153a7b85487b175a7847532b781b05121303210))).map Grid.toRows)
private def box22773_6_gram2_run0 : Option (Grid 12) := box22773_6_gram2_run0Rows.map Grid.ofRows
private theorem box22773_6_gram2_run0_eq : (box22773_6_gram0_right.bind (run row22773Orientation.signs 17 0xb05243a2b251a05121303210a1752153a7b85487b175a7847532b781b05121303210)) = box22773_6_gram2_run0 := by decide +kernel

private theorem box22773_6_gram2_run : box22773_6_gram0_right.bind (run row22773Orientation.signs 17 0xb05243a2b251a05121303210a1752153a7b85487b175a7847532b781b05121303210) = box22773_6_gram2_run0 :=
  box22773_6_gram2_run0_eq

private def box22773_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram2_run0 0 0 3 4 (112574220911720) false).map Grid.toRows)
private def box22773_6_gram2_left : Option (Grid 12) := box22773_6_gram2_leftRows.map Grid.ofRows
private theorem box22773_6_gram2_left_eq : splitChild? row22773Orientation.signs box22773_6_gram2_run0 0 0 3 4 (112574220911720) false = box22773_6_gram2_left := by decide +kernel

private def box22773_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram2_run0 0 0 3 4 (112574220911720) true).map Grid.toRows)
private def box22773_6_gram2_right : Option (Grid 12) := box22773_6_gram2_rightRows.map Grid.ofRows
private theorem box22773_6_gram2_right_eq : splitChild? row22773Orientation.signs box22773_6_gram2_run0 0 0 3 4 (112574220911720) true = box22773_6_gram2_right := by decide +kernel

private def box22773_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram2_left.bind (run row22773Orientation.signs 5 0xa6b56490b4a554314031))).map Grid.toRows)
private def box22773_6_gram3_run0 : Option (Grid 12) := box22773_6_gram3_run0Rows.map Grid.ofRows
private theorem box22773_6_gram3_run0_eq : (box22773_6_gram2_left.bind (run row22773Orientation.signs 5 0xa6b56490b4a554314031)) = box22773_6_gram3_run0 := by decide +kernel

private theorem box22773_6_gram3_run : box22773_6_gram2_left.bind (run row22773Orientation.signs 5 0xa6b56490b4a554314031) = box22773_6_gram3_run0 :=
  box22773_6_gram3_run0_eq

private def box22773_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram3_run0 0 0 3 4 (80307686742301) false).map Grid.toRows)
private def box22773_6_gram3_left : Option (Grid 12) := box22773_6_gram3_leftRows.map Grid.ofRows
private theorem box22773_6_gram3_left_eq : splitChild? row22773Orientation.signs box22773_6_gram3_run0 0 0 3 4 (80307686742301) false = box22773_6_gram3_left := by decide +kernel

private def box22773_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_6_gram3_run0 0 0 3 4 (80307686742301) true).map Grid.toRows)
private def box22773_6_gram3_right : Option (Grid 12) := box22773_6_gram3_rightRows.map Grid.ofRows
private theorem box22773_6_gram3_right_eq : splitChild? row22773Orientation.signs box22773_6_gram3_run0 0 0 3 4 (80307686742301) true = box22773_6_gram3_right := by decide +kernel

private def box22773_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431))).map Grid.toRows)
private def box22773_6_gram4_run0 : Option (Grid 12) := box22773_6_gram4_run0Rows.map Grid.ofRows
private theorem box22773_6_gram4_run0_eq : (box22773_6_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431)) = box22773_6_gram4_run0 := by decide +kernel

private theorem box22773_6_gram4_run : box22773_6_gram3_left.bind (run row22773Orientation.signs 7 0x40b6b4a554a3b0434051b3415431) = box22773_6_gram4_run0 :=
  box22773_6_gram4_run0_eq

def box22773_6_gram4 : Tree 12 := .close 7 0x40b6b4a554a3b0434051b3415431
private theorem box22773_6_gram4_checked : box22773_6_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_6_gram4_run (by decide +kernel)

private def box22773_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram3_right.bind (run row22773Orientation.signs 23 0x40a6a096a6b5a04365b2a3b2b352b2512130321021b7b2a6b296a6b565a2b94192a06490b460a6409143a0434031))).map Grid.toRows)
private def box22773_6_gram5_run0 : Option (Grid 12) := box22773_6_gram5_run0Rows.map Grid.ofRows
private theorem box22773_6_gram5_run0_eq : (box22773_6_gram3_right.bind (run row22773Orientation.signs 23 0x40a6a096a6b5a04365b2a3b2b352b2512130321021b7b2a6b296a6b565a2b94192a06490b460a6409143a0434031)) = box22773_6_gram5_run0 := by decide +kernel

private theorem box22773_6_gram5_run : box22773_6_gram3_right.bind (run row22773Orientation.signs 23 0x40a6a096a6b5a04365b2a3b2b352b2512130321021b7b2a6b296a6b565a2b94192a06490b460a6409143a0434031) = box22773_6_gram5_run0 :=
  box22773_6_gram5_run0_eq

def box22773_6_gram5 : Tree 12 := .close 23 0x40a6a096a6b5a04365b2a3b2b352b2512130321021b7b2a6b296a6b565a2b94192a06490b460a6409143a0434031
private theorem box22773_6_gram5_checked : box22773_6_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_6_gram5_run (by decide +kernel)

def box22773_6_gram3 : Tree 12 := .split 5 0xa6b56490b4a554314031 3 4 (80307686742301) box22773_6_gram4 box22773_6_gram5
private theorem box22773_6_gram3_checked : box22773_6_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_6_gram3_run box22773_6_gram3_left_eq box22773_6_gram3_right_eq box22773_6_gram4_checked box22773_6_gram5_checked

private def box22773_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram2_right.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a87385847571b454a392a342a3b08321535371b341b031b460a3b871b4b083b341b460b083b3416490b460b0838043b34140316490b460b4a8b475847554a343a242314031))).map Grid.toRows)
private def box22773_6_gram6_run0 : Option (Grid 12) := box22773_6_gram6_run0Rows.map Grid.ofRows
private theorem box22773_6_gram6_run0_eq : (box22773_6_gram2_right.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a87385847571b454a392a342a3b08321535371b341b031b460a3b871b4b083b341b460b083b3416490b460b0838043b34140316490b460b4a8b475847554a343a242314031)) = box22773_6_gram6_run0 := by decide +kernel

private def box22773_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram6_run0.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a873858475))).map Grid.toRows)
private def box22773_6_gram6_run32 : Option (Grid 12) := box22773_6_gram6_run32Rows.map Grid.ofRows
private theorem box22773_6_gram6_run32_eq : (box22773_6_gram6_run0.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a873858475)) = box22773_6_gram6_run32 := by decide +kernel

private def box22773_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram6_run32.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b052))).map Grid.toRows)
private def box22773_6_gram6_run64 : Option (Grid 12) := box22773_6_gram6_run64Rows.map Grid.ofRows
private theorem box22773_6_gram6_run64_eq : (box22773_6_gram6_run32.bind (run row22773Orientation.signs 32 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b052)) = box22773_6_gram6_run64 := by decide +kernel

private def box22773_6_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_6_gram6_run64.bind (run row22773Orientation.signs 7 0xb462b25164b06490429092402130))).map Grid.toRows)
private def box22773_6_gram6_run96 : Option (Grid 12) := box22773_6_gram6_run96Rows.map Grid.ofRows
private theorem box22773_6_gram6_run96_eq : (box22773_6_gram6_run64.bind (run row22773Orientation.signs 7 0xb462b25164b06490429092402130)) = box22773_6_gram6_run96 := by decide +kernel

private theorem box22773_6_gram6_run : box22773_6_gram2_right.bind (run row22773Orientation.signs 103 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a87385847571b454a392a342a3b08321535371b341b031b460a3b871b4b083b341b460b083b3416490b460b0838043b34140316490b460b4a8b475847554a343a242314031) = box22773_6_gram6_run96 :=
  run_from_eq row22773Orientation.signs 32 71 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a87385847571b454a392a342a3b08321535371b341b031b460a3b871b4b083b341b460b083b3416490b460b0838043b34140316490b460b4a8b475847554a343a242314031 box22773_6_gram6_run0_eq (run_from_eq row22773Orientation.signs 32 39 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a873858475 box22773_6_gram6_run32_eq (run_from_eq row22773Orientation.signs 32 7 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b052 box22773_6_gram6_run64_eq (box22773_6_gram6_run96_eq)))

def box22773_6_gram6 : Tree 12 := .close 103 0xb462b25164b06490429092402130321042b792a642a6a6b521b5b4a5b264b06454a342a3b083605250b1b7815371b341543165b06490b460a640b210a6b5b4a571b480b4b06454a3b0838043b0525371b251a051b341543150314031b460a3b8b4a8b29673858475b175a17571b454a3b083804343a275325371b3414231b460b940924021303210b4a87385847571b454a392a342a3b08321535371b341b031b460a3b871b4b083b341b460b083b3416490b460b0838043b34140316490b460b4a8b475847554a343a242314031
private theorem box22773_6_gram6_checked : box22773_6_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_6_gram6_run (by decide +kernel)

def box22773_6_gram2 : Tree 12 := .split 17 0xb05243a2b251a05121303210a1752153a7b85487b175a7847532b781b05121303210 3 4 (112574220911720) box22773_6_gram3 box22773_6_gram6
private theorem box22773_6_gram2_checked : box22773_6_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_6_gram2_run box22773_6_gram2_left_eq box22773_6_gram2_right_eq box22773_6_gram3_checked box22773_6_gram6_checked

def box22773_6_gram0 : Tree 12 := .split 30 0xb17521537532b78153715031213032102153843021303210b3a57385215353718051502121303210ba85738521538571537173516490439021303210 4 8 (-113291593177482) box22773_6_gram1 box22773_6_gram2
private theorem box22773_6_gram0_checked : box22773_6_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_6_start = true :=
  Tree.checkToFrom_split_eq box22773_6_gram0_run box22773_6_gram0_left_eq box22773_6_gram0_right_eq box22773_6_gram1_checked box22773_6_gram2_checked

def box22773_6 : CoherenceTree 12 := .box box22773_6_gram0

theorem box22773_6_checked : box22773_6.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22773_6_gram0)
    box22773_6_start_eq box22773_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
