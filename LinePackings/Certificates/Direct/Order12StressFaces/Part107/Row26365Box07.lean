module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.box26365_7_gram72

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_7_gram5 : Tree 12 := .split 0 0x0 2 9 (-183543774278827) box26365_7_gram6 box26365_7_gram15
private theorem box26365_7_gram5_checked : box26365_7_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram5_run box26365_7_gram5_left_eq box26365_7_gram5_right_eq box26365_7_gram6_checked box26365_7_gram15_checked

def box26365_7_gram3 : Tree 12 := .split 0 0x0 2 4 (-144312247280537) box26365_7_gram4 box26365_7_gram5
private theorem box26365_7_gram3_checked : box26365_7_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram3_run box26365_7_gram3_left_eq box26365_7_gram3_right_eq box26365_7_gram4_checked box26365_7_gram5_checked

def box26365_7_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-160344178163677) box26365_7_gram3 box26365_7_gram30
private theorem box26365_7_gram2_checked : box26365_7_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram2_run box26365_7_gram2_left_eq box26365_7_gram2_right_eq box26365_7_gram3_checked box26365_7_gram30_checked

def box26365_7_gram1 : Tree 12 := .split 0 0x0 2 4 (-109257826106747) box26365_7_gram2 box26365_7_gram51
private theorem box26365_7_gram1_checked : box26365_7_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram1_run box26365_7_gram1_left_eq box26365_7_gram1_right_eq box26365_7_gram2_checked box26365_7_gram51_checked

def box26365_7_gram0 : Tree 12 := .split 8 0x21609043b382b0826081526180618531 2 9 (-113944985933378) box26365_7_gram1 box26365_7_gram72
private theorem box26365_7_gram0_checked : box26365_7_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_start = true :=
  Tree.checkToFrom_split_eq box26365_7_gram0_run box26365_7_gram0_left_eq box26365_7_gram0_right_eq box26365_7_gram1_checked box26365_7_gram72_checked

def box26365_7 : CoherenceTree 12 := .box box26365_7_gram0

theorem box26365_7_checked : box26365_7.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26365_7_gram0)
    box26365_7_start_eq box26365_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
