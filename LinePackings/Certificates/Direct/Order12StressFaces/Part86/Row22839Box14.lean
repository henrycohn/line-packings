module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14.box22839_14_gram104

/-! # Gram checks for row 22839 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22839_14_gram9 : Tree 12 := .split 0 0x0 0 5 (179132462528967) box22839_14_gram10 box22839_14_gram13
private theorem box22839_14_gram9_checked : box22839_14_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram9_run box22839_14_gram9_left_eq box22839_14_gram9_right_eq box22839_14_gram10_checked box22839_14_gram13_checked

def box22839_14_gram1 : Tree 12 := .split 8 0x2130a587753232102153a74343519541 4 5 (72262136199548) box22839_14_gram2 box22839_14_gram9
private theorem box22839_14_gram1_checked : box22839_14_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram1_run box22839_14_gram1_left_eq box22839_14_gram1_right_eq box22839_14_gram2_checked box22839_14_gram9_checked

def box22839_14_gram60 : Tree 12 := .split 0 0x0 4 5 (120713702512064) box22839_14_gram61 box22839_14_gram72
private theorem box22839_14_gram60_checked : box22839_14_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram60_run box22839_14_gram60_left_eq box22839_14_gram60_right_eq box22839_14_gram61_checked box22839_14_gram72_checked

def box22839_14_gram52 : Tree 12 := .split 0 0x0 0 5 (194230942135736) box22839_14_gram53 box22839_14_gram60
private theorem box22839_14_gram52_checked : box22839_14_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram52_run box22839_14_gram52_left_eq box22839_14_gram52_right_eq box22839_14_gram53_checked box22839_14_gram60_checked

def box22839_14_gram51 : Tree 12 := .split 0 0x0 4 5 (129620651455706) box22839_14_gram52 box22839_14_gram85
private theorem box22839_14_gram51_checked : box22839_14_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram51_run box22839_14_gram51_left_eq box22839_14_gram51_right_eq box22839_14_gram52_checked box22839_14_gram85_checked

def box22839_14_gram47 : Tree 12 := .split 3 0x649040519541 0 5 (179132462528967) box22839_14_gram48 box22839_14_gram51
private theorem box22839_14_gram47_checked : box22839_14_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box22839_14_gram47_run box22839_14_gram47_left_eq box22839_14_gram47_right_eq box22839_14_gram48_checked box22839_14_gram51_checked

def box22839_14_gram46 : Tree 12 := .split 14 0x32105487215384302130321021532130321021534390213032102153 4 5 (147434549342989) box22839_14_gram47 box22839_14_gram104
private theorem box22839_14_gram46_checked : box22839_14_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box22839_14_gram46_run box22839_14_gram46_left_eq box22839_14_gram46_right_eq box22839_14_gram47_checked box22839_14_gram104_checked

def box22839_14_gram0 : Tree 12 := .split 15 0x8051503150212130321064a9b3a9a0932153857153717351325185312130 4 5 (111806753568423) box22839_14_gram1 box22839_14_gram46
private theorem box22839_14_gram0_checked : box22839_14_gram0.checkToFrom row22839Orientation.signs (fun _ => false) box22839_14_start = true :=
  Tree.checkToFrom_split_eq box22839_14_gram0_run box22839_14_gram0_left_eq box22839_14_gram0_right_eq box22839_14_gram1_checked box22839_14_gram46_checked

def box22839_14 : CoherenceTree 12 := .box box22839_14_gram0

theorem box22839_14_checked : box22839_14.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22839Pattern) (s := row22839Orientation.signs) (cuts := row22839Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22839_14_gram0)
    box22839_14_start_eq box22839_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
