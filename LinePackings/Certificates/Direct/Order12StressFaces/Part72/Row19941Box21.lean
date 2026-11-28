module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram159
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram243
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram285
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram304
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram305
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram343
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.box19941_21_gram376

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box19941_21_gram12 : Tree 12 := .split 4 0x7083817393b887b3 1 11 (47813236682661) box19941_21_gram13 box19941_21_gram36
private theorem box19941_21_gram12_checked : box19941_21_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram12_run box19941_21_gram12_left_eq box19941_21_gram12_right_eq box19941_21_gram13_checked box19941_21_gram36_checked

def box19941_21_gram81 : Tree 12 := .split 0 0x0 4 11 (47813236682661) box19941_21_gram82 box19941_21_gram99
private theorem box19941_21_gram81_checked : box19941_21_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram81_run box19941_21_gram81_left_eq box19941_21_gram81_right_eq box19941_21_gram82_checked box19941_21_gram99_checked

def box19941_21_gram57 : Tree 12 := .split 2 0x817387b3 1 11 (47813236682661) box19941_21_gram58 box19941_21_gram81
private theorem box19941_21_gram57_checked : box19941_21_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram11_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram57_run box19941_21_gram57_left_eq box19941_21_gram57_right_eq box19941_21_gram58_checked box19941_21_gram81_checked

def box19941_21_gram11 : Tree 12 := .split 0 0x0 3 11 (-139263774643869) box19941_21_gram12 box19941_21_gram57
private theorem box19941_21_gram11_checked : box19941_21_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram10_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram11_run box19941_21_gram11_left_eq box19941_21_gram11_right_eq box19941_21_gram12_checked box19941_21_gram57_checked

def box19941_21_gram10 : Tree 12 := .split 0 0x0 4 11 (70675871172963) box19941_21_gram11 box19941_21_gram112
private theorem box19941_21_gram10_checked : box19941_21_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram4_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram10_run box19941_21_gram10_left_eq box19941_21_gram10_right_eq box19941_21_gram11_checked box19941_21_gram112_checked

def box19941_21_gram4 : Tree 12 := .split 1 0xb731 3 11 (-162126409134171) box19941_21_gram5 box19941_21_gram10
private theorem box19941_21_gram4_checked : box19941_21_gram4.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram3_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram4_run box19941_21_gram4_left_eq box19941_21_gram4_right_eq box19941_21_gram5_checked box19941_21_gram10_checked

def box19941_21_gram137 : Tree 12 := .split 1 0xb731 4 11 (70675871172963) box19941_21_gram138 box19941_21_gram159
private theorem box19941_21_gram137_checked : box19941_21_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram137_run box19941_21_gram137_left_eq box19941_21_gram137_right_eq box19941_21_gram138_checked box19941_21_gram159_checked

def box19941_21_gram3 : Tree 12 := .split 0 0x0 1 11 (70675871172963) box19941_21_gram4 box19941_21_gram137
private theorem box19941_21_gram3_checked : box19941_21_gram3.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram2_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram3_run box19941_21_gram3_left_eq box19941_21_gram3_right_eq box19941_21_gram4_checked box19941_21_gram137_checked

def box19941_21_gram2 : Tree 12 := .split 0 0x0 4 11 (116401140153567) box19941_21_gram3 box19941_21_gram166
private theorem box19941_21_gram2_checked : box19941_21_gram2.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram1_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram2_run box19941_21_gram2_left_eq box19941_21_gram2_right_eq box19941_21_gram3_checked box19941_21_gram166_checked

def box19941_21_gram242 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram243 box19941_21_gram268
private theorem box19941_21_gram242_checked : box19941_21_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram242_run box19941_21_gram242_left_eq box19941_21_gram242_right_eq box19941_21_gram243_checked box19941_21_gram268_checked

def box19941_21_gram241 : Tree 12 := .split 0 0x0 4 11 (70675871172963) box19941_21_gram242 box19941_21_gram285
private theorem box19941_21_gram241_checked : box19941_21_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram241_run box19941_21_gram241_left_eq box19941_21_gram241_right_eq box19941_21_gram242_checked box19941_21_gram285_checked

def box19941_21_gram240 : Tree 12 := .split 0 0x0 3 11 (-70675871172964) box19941_21_gram241 box19941_21_gram304
private theorem box19941_21_gram240_checked : box19941_21_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram240_run box19941_21_gram240_left_eq box19941_21_gram240_right_eq box19941_21_gram241_checked box19941_21_gram304_checked

def box19941_21_gram182 : Tree 12 := .split 0 0x0 1 11 (70675871172963) box19941_21_gram183 box19941_21_gram240
private theorem box19941_21_gram182_checked : box19941_21_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram182_run box19941_21_gram182_left_eq box19941_21_gram182_right_eq box19941_21_gram183_checked box19941_21_gram240_checked

def box19941_21_gram181 : Tree 12 := .split 1 0xb083 4 11 (116401140153567) box19941_21_gram182 box19941_21_gram305
private theorem box19941_21_gram181_checked : box19941_21_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram181_run box19941_21_gram181_left_eq box19941_21_gram181_right_eq box19941_21_gram182_checked box19941_21_gram305_checked

def box19941_21_gram1 : Tree 12 := .split 20 0x42106052657150218230213063206120321061532153605275326032502121303210215321303210 3 11 (-116401140153567) box19941_21_gram2 box19941_21_gram181
private theorem box19941_21_gram1_checked : box19941_21_gram1.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram0_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram1_run box19941_21_gram1_left_eq box19941_21_gram1_right_eq box19941_21_gram2_checked box19941_21_gram181_checked

def box19941_21_gram342 : Tree 12 := .split 28 0x321072536153215360326571b25121306120421032102153213032102153213032102153605275322130321021536032b351502121303210 4 11 (116401140153567) box19941_21_gram343 box19941_21_gram376
private theorem box19941_21_gram342_checked : box19941_21_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram342_run box19941_21_gram342_left_eq box19941_21_gram342_right_eq box19941_21_gram343_checked box19941_21_gram376_checked

def box19941_21_gram0 : Tree 12 := .split 20 0x21302153321021532130321021532130321021532130321021533210215343713251753121303210 1 11 (116401140153567) box19941_21_gram1 box19941_21_gram342
private theorem box19941_21_gram0_checked : box19941_21_gram0.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_start = true :=
  Tree.checkToFrom_split_eq box19941_21_gram0_run box19941_21_gram0_left_eq box19941_21_gram0_right_eq box19941_21_gram1_checked box19941_21_gram342_checked

def box19941_21 : CoherenceTree 12 := .box box19941_21_gram0

theorem box19941_21_checked : box19941_21.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) (207666960161307, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19941Pattern) (s := row19941Orientation.signs) (cuts := row19941Cuts)
    (finish := (fun _ _ => false)) (b := (207666960161307, 207851678114774)) (t := box19941_21_gram0)
    box19941_21_start_eq box19941_21_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
