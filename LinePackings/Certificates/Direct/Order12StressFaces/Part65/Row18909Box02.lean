module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.box18909_2_gram198

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box18909_2_gram19 : Tree 12 := .split 0 0x0 1 9 (79484093077003) box18909_2_gram20 box18909_2_gram63
private theorem box18909_2_gram19_checked : box18909_2_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram19_run box18909_2_gram19_left_eq box18909_2_gram19_right_eq box18909_2_gram20_checked box18909_2_gram63_checked

def box18909_2_gram1 : Tree 12 := .split 15 0x213063204210321072532153605282302130321021539351502121303210 3 9 (-96301729916463) box18909_2_gram2 box18909_2_gram19
private theorem box18909_2_gram1_checked : box18909_2_gram1.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram1_run box18909_2_gram1_left_eq box18909_2_gram1_right_eq box18909_2_gram2_checked box18909_2_gram19_checked

def box18909_2_gram129 : Tree 12 := .split 5 0x91747491917474919174 3 9 (-63039195157743) box18909_2_gram130 box18909_2_gram145
private theorem box18909_2_gram129_checked : box18909_2_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram129_run box18909_2_gram129_left_eq box18909_2_gram129_right_eq box18909_2_gram130_checked box18909_2_gram145_checked

def box18909_2_gram99 : Tree 12 := .split 0 0x0 1 9 (79484093077003) box18909_2_gram100 box18909_2_gram129
private theorem box18909_2_gram99_checked : box18909_2_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram98_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram99_run box18909_2_gram99_left_eq box18909_2_gram99_right_eq box18909_2_gram100_checked box18909_2_gram129_checked

def box18909_2_gram182 : Tree 12 := .split 7 0x9174749191747491917474919174 3 9 (-63039195157743) box18909_2_gram183 box18909_2_gram198
private theorem box18909_2_gram182_checked : box18909_2_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram182_run box18909_2_gram182_left_eq box18909_2_gram182_right_eq box18909_2_gram183_checked box18909_2_gram198_checked

def box18909_2_gram176 : Tree 12 := .split 0 0x0 1 9 (79484093077003) box18909_2_gram177 box18909_2_gram182
private theorem box18909_2_gram176_checked : box18909_2_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram176_run box18909_2_gram176_left_eq box18909_2_gram176_right_eq box18909_2_gram177_checked box18909_2_gram182_checked

def box18909_2_gram98 : Tree 12 := .split 0 0x0 5 9 (127393884451395) box18909_2_gram99 box18909_2_gram176
private theorem box18909_2_gram98_checked : box18909_2_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram98_run box18909_2_gram98_left_eq box18909_2_gram98_right_eq box18909_2_gram99_checked box18909_2_gram176_checked

def box18909_2_gram72 : Tree 12 := .split 18 0x823021304210321021536052213032102153213032102153502121303210215321303210 3 9 (-110324860391599) box18909_2_gram73 box18909_2_gram98
private theorem box18909_2_gram72_checked : box18909_2_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram72_run box18909_2_gram72_left_eq box18909_2_gram72_right_eq box18909_2_gram73_checked box18909_2_gram98_checked

def box18909_2_gram0 : Tree 12 := .split 25 0x2153213032102153213032102153213032102153213032102153213032102153213032102153a1759571a471438021303210 5 9 (50210988201028) box18909_2_gram1 box18909_2_gram72
private theorem box18909_2_gram0_checked : box18909_2_gram0.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_start = true :=
  Tree.checkToFrom_split_eq box18909_2_gram0_run box18909_2_gram0_left_eq box18909_2_gram0_right_eq box18909_2_gram1_checked box18909_2_gram72_checked

def box18909_2 : CoherenceTree 12 := .box box18909_2_gram0

theorem box18909_2_checked : box18909_2.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18909Pattern) (s := row18909Orientation.signs) (cuts := row18909Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18909_2_gram0)
    box18909_2_start_eq box18909_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
