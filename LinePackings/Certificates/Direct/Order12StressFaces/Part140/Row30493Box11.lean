module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.box30493_11_gram220

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_11_gram20 : Tree 12 := .split 1 0x7032 3 5 (-105438220737365) box30493_11_gram21 box30493_11_gram36
private theorem box30493_11_gram20_checked : box30493_11_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram20_run box30493_11_gram20_left_eq box30493_11_gram20_right_eq box30493_11_gram21_checked box30493_11_gram36_checked

def box30493_11_gram19 : Tree 12 := .split 0 0x0 2 3 (83279475264134) box30493_11_gram20 box30493_11_gram51
private theorem box30493_11_gram19_checked : box30493_11_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram19_run box30493_11_gram19_left_eq box30493_11_gram19_right_eq box30493_11_gram20_checked box30493_11_gram51_checked

def box30493_11_gram73 : Tree 12 := .split 2 0x87207032 3 5 (-82597577785289) box30493_11_gram74 box30493_11_gram85
private theorem box30493_11_gram73_checked : box30493_11_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram73_run box30493_11_gram73_left_eq box30493_11_gram73_right_eq box30493_11_gram74_checked box30493_11_gram85_checked

def box30493_11_gram96 : Tree 12 := .split 2 0x95327032 3 5 (-82597577785289) box30493_11_gram97 box30493_11_gram112
private theorem box30493_11_gram96_checked : box30493_11_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram96_run box30493_11_gram96_left_eq box30493_11_gram96_right_eq box30493_11_gram97_checked box30493_11_gram112_checked

def box30493_11_gram72 : Tree 12 := .split 0 0x0 2 3 (83279475264134) box30493_11_gram73 box30493_11_gram96
private theorem box30493_11_gram72_checked : box30493_11_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram72_run box30493_11_gram72_left_eq box30493_11_gram72_right_eq box30493_11_gram73_checked box30493_11_gram96_checked

def box30493_11_gram18 : Tree 12 := .split 0 0x0 3 5 (-94017899261327) box30493_11_gram19 box30493_11_gram72
private theorem box30493_11_gram18_checked : box30493_11_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram18_run box30493_11_gram18_left_eq box30493_11_gram18_right_eq box30493_11_gram19_checked box30493_11_gram72_checked

def box30493_11_gram16 : Tree 12 := .split 0 0x0 2 3 (64018306977789) box30493_11_gram17 box30493_11_gram18
private theorem box30493_11_gram16_checked : box30493_11_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram16_run box30493_11_gram16_left_eq box30493_11_gram16_right_eq box30493_11_gram17_checked box30493_11_gram18_checked

def box30493_11_gram144 : Tree 12 := .split 0 0x0 3 5 (-59756934833213) box30493_11_gram145 box30493_11_gram158
private theorem box30493_11_gram144_checked : box30493_11_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram144_run box30493_11_gram144_left_eq box30493_11_gram144_right_eq box30493_11_gram145_checked box30493_11_gram158_checked

def box30493_11_gram130 : Tree 12 := .split 0 0x0 2 3 (83279475264134) box30493_11_gram131 box30493_11_gram144
private theorem box30493_11_gram130_checked : box30493_11_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram129_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram130_run box30493_11_gram130_left_eq box30493_11_gram130_right_eq box30493_11_gram131_checked box30493_11_gram144_checked

def box30493_11_gram165 : Tree 12 := .split 3 0xb37550739853 2 3 (83279475264134) box30493_11_gram166 box30493_11_gram169
private theorem box30493_11_gram165_checked : box30493_11_gram165.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram129_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram165_run box30493_11_gram165_left_eq box30493_11_gram165_right_eq box30493_11_gram166_checked box30493_11_gram169_checked

def box30493_11_gram129 : Tree 12 := .split 1 0x7032 3 5 (-48336613357175) box30493_11_gram130 box30493_11_gram165
private theorem box30493_11_gram129_checked : box30493_11_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram127_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram129_run box30493_11_gram129_left_eq box30493_11_gram129_right_eq box30493_11_gram130_checked box30493_11_gram165_checked

def box30493_11_gram127 : Tree 12 := .split 0 0x0 2 3 (64018306977789) box30493_11_gram128 box30493_11_gram129
private theorem box30493_11_gram127_checked : box30493_11_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram127_run box30493_11_gram127_left_eq box30493_11_gram127_right_eq box30493_11_gram128_checked box30493_11_gram129_checked

def box30493_11_gram15 : Tree 12 := .split 0 0x0 3 5 (-71177256309251) box30493_11_gram16 box30493_11_gram127
private theorem box30493_11_gram15_checked : box30493_11_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram15_run box30493_11_gram15_left_eq box30493_11_gram15_right_eq box30493_11_gram16_checked box30493_11_gram127_checked

def box30493_11_gram194 : Tree 12 := .split 0 0x0 2 3 (118173403701595) box30493_11_gram195 box30493_11_gram206
private theorem box30493_11_gram194_checked : box30493_11_gram194.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram193_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram194_run box30493_11_gram194_left_eq box30493_11_gram194_right_eq box30493_11_gram195_checked box30493_11_gram206_checked

def box30493_11_gram193 : Tree 12 := .split 1 0x7032 3 5 (-48336613357175) box30493_11_gram194 box30493_11_gram211
private theorem box30493_11_gram193_checked : box30493_11_gram193.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram192_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram193_run box30493_11_gram193_left_eq box30493_11_gram193_right_eq box30493_11_gram194_checked box30493_11_gram211_checked

def box30493_11_gram192 : Tree 12 := .split 3 0xb375b3653265 2 3 (133806163852711) box30493_11_gram193 box30493_11_gram220
private theorem box30493_11_gram192_checked : box30493_11_gram192.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram176_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram192_run box30493_11_gram192_left_eq box30493_11_gram192_right_eq box30493_11_gram193_checked box30493_11_gram220_checked

def box30493_11_gram176 : Tree 12 := .split 2 0x98322130 3 5 (-71177256309251) box30493_11_gram177 box30493_11_gram192
private theorem box30493_11_gram176_checked : box30493_11_gram176.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram176_run box30493_11_gram176_left_eq box30493_11_gram176_right_eq box30493_11_gram177_checked box30493_11_gram192_checked

def box30493_11_gram14 : Tree 12 := .split 0 0x0 2 3 (102540643550480) box30493_11_gram15 box30493_11_gram176
private theorem box30493_11_gram14_checked : box30493_11_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram14_run box30493_11_gram14_left_eq box30493_11_gram14_right_eq box30493_11_gram15_checked box30493_11_gram176_checked

def box30493_11_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-116858542213403) box30493_11_gram1 box30493_11_gram14
private theorem box30493_11_gram0_checked : box30493_11_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_start = true :=
  Tree.checkToFrom_split_eq box30493_11_gram0_run box30493_11_gram0_left_eq box30493_11_gram0_right_eq box30493_11_gram1_checked box30493_11_gram14_checked

def box30493_11 : CoherenceTree 12 := .box box30493_11_gram0

theorem box30493_11_checked : box30493_11.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30493_11_gram0)
    box30493_11_start_eq box30493_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
