module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.box30498_10_gram106

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30498_10_gram38 : Tree 12 := .split 2 0x70a676a2 5 10 (80078080064923) box30498_10_gram39 box30498_10_gram50
private theorem box30498_10_gram38_checked : box30498_10_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram38_run box30498_10_gram38_left_eq box30498_10_gram38_right_eq box30498_10_gram39_checked box30498_10_gram50_checked

def box30498_10_gram24 : Tree 12 := .split 0 0x0 2 10 (-92325316922573) box30498_10_gram25 box30498_10_gram38
private theorem box30498_10_gram24_checked : box30498_10_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram24_run box30498_10_gram24_left_eq box30498_10_gram24_right_eq box30498_10_gram25_checked box30498_10_gram38_checked

def box30498_10_gram4 : Tree 12 := .split 3 0x70a676a2a082 5 10 (61520626331365) box30498_10_gram5 box30498_10_gram24
private theorem box30498_10_gram4_checked : box30498_10_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram4_run box30498_10_gram4_left_eq box30498_10_gram4_right_eq box30498_10_gram5_checked box30498_10_gram24_checked

def box30498_10_gram3 : Tree 12 := .split 0 0x0 2 10 (-69685450903132) box30498_10_gram4 box30498_10_gram71
private theorem box30498_10_gram3_checked : box30498_10_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram3_run box30498_10_gram3_left_eq box30498_10_gram3_right_eq box30498_10_gram4_checked box30498_10_gram71_checked

def box30498_10_gram77 : Tree 12 := .split 0 0x0 2 10 (-81005383912853) box30498_10_gram78 box30498_10_gram85
private theorem box30498_10_gram77_checked : box30498_10_gram77.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram77_run box30498_10_gram77_left_eq box30498_10_gram77_right_eq box30498_10_gram78_checked box30498_10_gram85_checked

def box30498_10_gram76 : Tree 12 := .split 2 0x876276a2 5 10 (114841286720352) box30498_10_gram77 box30498_10_gram98
private theorem box30498_10_gram76_checked : box30498_10_gram76.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram76_run box30498_10_gram76_left_eq box30498_10_gram76_right_eq box30498_10_gram77_checked box30498_10_gram98_checked

def box30498_10_gram74 : Tree 12 := .split 1 0xb7a5 2 10 (-92325316922573) box30498_10_gram75 box30498_10_gram76
private theorem box30498_10_gram74_checked : box30498_10_gram74.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram74_run box30498_10_gram74_left_eq box30498_10_gram74_right_eq box30498_10_gram75_checked box30498_10_gram76_checked

def box30498_10_gram73 : Tree 12 := .split 2 0x703232a7 5 10 (131047039642224) box30498_10_gram74 box30498_10_gram105
private theorem box30498_10_gram73_checked : box30498_10_gram73.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram73_run box30498_10_gram73_left_eq box30498_10_gram73_right_eq box30498_10_gram74_checked box30498_10_gram105_checked

def box30498_10_gram72 : Tree 12 := .split 1 0xa375 2 10 (-69685450903132) box30498_10_gram73 box30498_10_gram106
private theorem box30498_10_gram72_checked : box30498_10_gram72.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram72_run box30498_10_gram72_left_eq box30498_10_gram72_right_eq box30498_10_gram73_checked box30498_10_gram106_checked

def box30498_10_gram2 : Tree 12 := .split 1 0xa062 5 10 (98635533798481) box30498_10_gram3 box30498_10_gram72
private theorem box30498_10_gram2_checked : box30498_10_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram2_run box30498_10_gram2_left_eq box30498_10_gram2_right_eq box30498_10_gram3_checked box30498_10_gram72_checked

def box30498_10_gram0 : Tree 12 := .split 4 0x5497a397a2869574 2 10 (-114965182942013) box30498_10_gram1 box30498_10_gram2
private theorem box30498_10_gram0_checked : box30498_10_gram0.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_start = true :=
  Tree.checkToFrom_split_eq box30498_10_gram0_run box30498_10_gram0_left_eq box30498_10_gram0_right_eq box30498_10_gram1_checked box30498_10_gram2_checked

def box30498_10 : CoherenceTree 12 := .box box30498_10_gram0

theorem box30498_10_checked : box30498_10.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30498Pattern) (s := row30498Orientation.signs) (cuts := row30498Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30498_10_gram0)
    box30498_10_start_eq box30498_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
