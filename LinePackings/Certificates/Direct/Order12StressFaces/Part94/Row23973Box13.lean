module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box13.box23973_13_gram48

/-! # Gram checks for row 23973 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_13_gram17 : Tree 12 := .split 10 0x4253743232404253405143215021213032404253 0 7 (171409708018071) box23973_13_gram18 box23973_13_gram21
private theorem box23973_13_gram17_checked : box23973_13_gram17.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box23973_13_gram17_run box23973_13_gram17_left_eq box23973_13_gram17_right_eq box23973_13_gram18_checked box23973_13_gram21_checked

def box23973_13_gram11 : Tree 12 := .split 0 0x0 1 2 (82922926006969) box23973_13_gram12 box23973_13_gram17
private theorem box23973_13_gram11_checked : box23973_13_gram11.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box23973_13_gram11_run box23973_13_gram11_left_eq box23973_13_gram11_right_eq box23973_13_gram12_checked box23973_13_gram17_checked

def box23973_13_gram38 : Tree 12 := .split 13 0xb781324071204051432150212130324042534051432150212130 0 7 (196443226563072) box23973_13_gram39 box23973_13_gram48
private theorem box23973_13_gram38_checked : box23973_13_gram38.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box23973_13_gram38_run box23973_13_gram38_left_eq box23973_13_gram38_right_eq box23973_13_gram39_checked box23973_13_gram48_checked

def box23973_13_gram30 : Tree 12 := .split 0 0x0 1 2 (82922926006969) box23973_13_gram31 box23973_13_gram38
private theorem box23973_13_gram30_checked : box23973_13_gram30.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box23973_13_gram30_run box23973_13_gram30_left_eq box23973_13_gram30_right_eq box23973_13_gram31_checked box23973_13_gram38_checked

def box23973_13_gram10 : Tree 12 := .split 0 0x0 0 7 (183926467290572) box23973_13_gram11 box23973_13_gram30
private theorem box23973_13_gram10_checked : box23973_13_gram10.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_13_gram10_run box23973_13_gram10_left_eq box23973_13_gram10_right_eq box23973_13_gram11_checked box23973_13_gram30_checked

def box23973_13_gram0 : Tree 12 := .split 18 0x32404253405143215021324021304321324042534321213032104251b041214021303210 0 7 (158892948745571) box23973_13_gram1 box23973_13_gram10
private theorem box23973_13_gram0_checked : box23973_13_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_13_start = true :=
  Tree.checkToFrom_split_eq box23973_13_gram0_run box23973_13_gram0_left_eq box23973_13_gram0_right_eq box23973_13_gram1_checked box23973_13_gram10_checked

def box23973_13 : CoherenceTree 12 := .box box23973_13_gram0

theorem box23973_13_checked : box23973_13.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23973_13_gram0)
    box23973_13_start_eq box23973_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
