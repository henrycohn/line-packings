module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15.box12268_15_gram58

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_15_gram25 : Tree 12 := .split 2 0xa7b6b386 6 8 (-51243314361845) box12268_15_gram26 box12268_15_gram39
private theorem box12268_15_gram25_checked : box12268_15_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_15_gram25_run box12268_15_gram25_left_eq box12268_15_gram25_right_eq box12268_15_gram26_checked box12268_15_gram39_checked

def box12268_15_gram24 : Tree 12 := .split 0 0x0 6 11 (-72133708194380) box12268_15_gram25 box12268_15_gram58
private theorem box12268_15_gram24_checked : box12268_15_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram24_run box12268_15_gram24_left_eq box12268_15_gram24_right_eq box12268_15_gram25_checked box12268_15_gram58_checked

def box12268_15_gram12 : Tree 12 := .split 0 0x0 6 8 (-72610256770087) box12268_15_gram13 box12268_15_gram24
private theorem box12268_15_gram12_checked : box12268_15_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram12_run box12268_15_gram12_left_eq box12268_15_gram12_right_eq box12268_15_gram13_checked box12268_15_gram24_checked

def box12268_15_gram2 : Tree 12 := .split 0 0x0 6 11 (-114391044435157) box12268_15_gram3 box12268_15_gram12
private theorem box12268_15_gram2_checked : box12268_15_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_15_gram2_run box12268_15_gram2_left_eq box12268_15_gram2_right_eq box12268_15_gram3_checked box12268_15_gram12_checked

def box12268_15_gram0 : Tree 12 := .split 13 0x32102130321082b5b2a521303210213074b9a3b7b3758753a7b2 6 8 (-115344141586572) box12268_15_gram1 box12268_15_gram2
private theorem box12268_15_gram0_checked : box12268_15_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_15_start = true :=
  Tree.checkToFrom_split_eq box12268_15_gram0_run box12268_15_gram0_left_eq box12268_15_gram0_right_eq box12268_15_gram1_checked box12268_15_gram2_checked

def box12268_15 : CoherenceTree 12 := .box box12268_15_gram0

theorem box12268_15_checked : box12268_15.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12268_15_gram0)
    box12268_15_start_eq box12268_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
