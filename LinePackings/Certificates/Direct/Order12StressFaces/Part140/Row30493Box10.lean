module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram154
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram203
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.box30493_10_gram212

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_10_gram21 : Tree 12 := .split 1 0xb361 2 3 (83137151660413) box30493_10_gram22 box30493_10_gram51
private theorem box30493_10_gram21_checked : box30493_10_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram21_run box30493_10_gram21_left_eq box30493_10_gram21_right_eq box30493_10_gram22_checked box30493_10_gram51_checked

def box30493_10_gram96 : Tree 12 := .split 3 0x872095327032 3 5 (-81732581130039) box30493_10_gram97 box30493_10_gram112
private theorem box30493_10_gram96_checked : box30493_10_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram96_run box30493_10_gram96_left_eq box30493_10_gram96_right_eq box30493_10_gram97_checked box30493_10_gram112_checked

def box30493_10_gram72 : Tree 12 := .split 0 0x0 2 3 (83137151660413) box30493_10_gram73 box30493_10_gram96
private theorem box30493_10_gram72_checked : box30493_10_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram72_run box30493_10_gram72_left_eq box30493_10_gram72_right_eq box30493_10_gram73_checked box30493_10_gram96_checked

def box30493_10_gram20 : Tree 12 := .split 0 0x0 3 5 (-93197953583197) box30493_10_gram21 box30493_10_gram72
private theorem box30493_10_gram20_checked : box30493_10_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram20_run box30493_10_gram20_left_eq box30493_10_gram20_right_eq box30493_10_gram21_checked box30493_10_gram72_checked

def box30493_10_gram18 : Tree 12 := .split 0 0x0 2 3 (63560007395025) box30493_10_gram19 box30493_10_gram20
private theorem box30493_10_gram18_checked : box30493_10_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram18_run box30493_10_gram18_left_eq box30493_10_gram18_right_eq box30493_10_gram19_checked box30493_10_gram20_checked

def box30493_10_gram140 : Tree 12 := .split 0 0x0 3 5 (-58801836223724) box30493_10_gram141 box30493_10_gram154
private theorem box30493_10_gram140_checked : box30493_10_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram130_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram140_run box30493_10_gram140_left_eq box30493_10_gram140_right_eq box30493_10_gram141_checked box30493_10_gram154_checked

def box30493_10_gram130 : Tree 12 := .split 0 0x0 2 3 (83137151660413) box30493_10_gram131 box30493_10_gram140
private theorem box30493_10_gram130_checked : box30493_10_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram130_run box30493_10_gram130_left_eq box30493_10_gram130_right_eq box30493_10_gram131_checked box30493_10_gram140_checked

def box30493_10_gram129 : Tree 12 := .split 1 0x7032 3 5 (-47336463770566) box30493_10_gram130 box30493_10_gram161
private theorem box30493_10_gram129_checked : box30493_10_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram127_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram129_run box30493_10_gram129_left_eq box30493_10_gram129_right_eq box30493_10_gram130_checked box30493_10_gram161_checked

def box30493_10_gram127 : Tree 12 := .split 0 0x0 2 3 (63560007395025) box30493_10_gram128 box30493_10_gram129
private theorem box30493_10_gram127_checked : box30493_10_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram127_run box30493_10_gram127_left_eq box30493_10_gram127_right_eq box30493_10_gram128_checked box30493_10_gram129_checked

def box30493_10_gram17 : Tree 12 := .split 0 0x0 3 5 (-70267208676881) box30493_10_gram18 box30493_10_gram127
private theorem box30493_10_gram17_checked : box30493_10_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram17_run box30493_10_gram17_left_eq box30493_10_gram17_right_eq box30493_10_gram18_checked box30493_10_gram127_checked

def box30493_10_gram187 : Tree 12 := .split 1 0x7032 3 5 (-47336463770566) box30493_10_gram188 box30493_10_gram203
private theorem box30493_10_gram187_checked : box30493_10_gram187.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram186_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram187_run box30493_10_gram187_left_eq box30493_10_gram187_right_eq box30493_10_gram188_checked box30493_10_gram203_checked

def box30493_10_gram186 : Tree 12 := .split 2 0xb3753265 2 3 (134603853777524) box30493_10_gram187 box30493_10_gram212
private theorem box30493_10_gram186_checked : box30493_10_gram186.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram168_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram186_run box30493_10_gram186_left_eq box30493_10_gram186_right_eq box30493_10_gram187_checked box30493_10_gram212_checked

def box30493_10_gram168 : Tree 12 := .split 2 0x98322130 3 5 (-70267208676881) box30493_10_gram169 box30493_10_gram186
private theorem box30493_10_gram168_checked : box30493_10_gram168.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram168_run box30493_10_gram168_left_eq box30493_10_gram168_right_eq box30493_10_gram169_checked box30493_10_gram186_checked

def box30493_10_gram16 : Tree 12 := .split 0 0x0 2 3 (102714295925801) box30493_10_gram17 box30493_10_gram168
private theorem box30493_10_gram16_checked : box30493_10_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram16_run box30493_10_gram16_left_eq box30493_10_gram16_right_eq box30493_10_gram17_checked box30493_10_gram168_checked

def box30493_10_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-116128698489512) box30493_10_gram1 box30493_10_gram16
private theorem box30493_10_gram0_checked : box30493_10_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_start = true :=
  Tree.checkToFrom_split_eq box30493_10_gram0_run box30493_10_gram0_left_eq box30493_10_gram0_right_eq box30493_10_gram1_checked box30493_10_gram16_checked

def box30493_10 : CoherenceTree 12 := .box box30493_10_gram0

theorem box30493_10_checked : box30493_10.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30493_10_gram0)
    box30493_10_start_eq box30493_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
