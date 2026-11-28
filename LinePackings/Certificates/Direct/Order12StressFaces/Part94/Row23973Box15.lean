module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.box23973_15_gram88

/-! # Gram checks for row 23973 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_15_gram14 : Tree 12 := .split 24 0xa2414253a143a34032402140a072635265424051a24153214253a243a1434321502132402140a3544051532143215021 0 7 (172180767315661) box23973_15_gram15 box23973_15_gram20
private theorem box23973_15_gram14_checked : box23973_15_gram14.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram14_run box23973_15_gram14_left_eq box23973_15_gram14_right_eq box23973_15_gram15_checked box23973_15_gram20_checked

def box23973_15_gram39 : Tree 12 := .split 8 0xa243a1757532a143a372732121307120 1 2 (96593635421364) box23973_15_gram40 box23973_15_gram47
private theorem box23973_15_gram39_checked : box23973_15_gram39.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram39_run box23973_15_gram39_left_eq box23973_15_gram39_right_eq box23973_15_gram40_checked box23973_15_gram47_checked

def box23973_15_gram29 : Tree 12 := .split 14 0x42537432324040514321502121304253324042534051432150212130 0 7 (172180767315661) box23973_15_gram30 box23973_15_gram39
private theorem box23973_15_gram29_checked : box23973_15_gram29.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram29_run box23973_15_gram29_left_eq box23973_15_gram29_right_eq box23973_15_gram30_checked box23973_15_gram39_checked

def box23973_15_gram13 : Tree 12 := .split 0 0x0 1 2 (84673913838104) box23973_15_gram14 box23973_15_gram29
private theorem box23973_15_gram13_checked : box23973_15_gram13.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram13_run box23973_15_gram13_left_eq box23973_15_gram13_right_eq box23973_15_gram14_checked box23973_15_gram29_checked

def box23973_15_gram59 : Tree 12 := .split 80 0xb15461936342b0426042b26164b0b5846193b283b3426342b0426042853281328271b26164b085b46193b283b3426342b0426042843281328271b26164b06193b283b3426342b04260428132b26164b06193b283b34263426142b0426042827164b06193b283b342634260428132827164b0b042604295328132827164b0b28392439143b342b04281328271b283b34281328271813282718132b28182717120 1 2 (75213843079699) box23973_15_gram60 box23973_15_gram61
private theorem box23973_15_gram59_checked : box23973_15_gram59.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram59_run box23973_15_gram59_left_eq box23973_15_gram59_right_eq box23973_15_gram60_checked box23973_15_gram61_checked

def box23973_15_gram49 : Tree 12 := .split 18 0xb3544253b54253214321b240324021404253405153214321502132402140405143215021 0 7 (197192827538179) box23973_15_gram50 box23973_15_gram59
private theorem box23973_15_gram49_checked : box23973_15_gram49.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram49_run box23973_15_gram49_left_eq box23973_15_gram49_right_eq box23973_15_gram50_checked box23973_15_gram59_checked

def box23973_15_gram67 : Tree 12 := .split 1 0x7320 1 2 (96593635421364) box23973_15_gram68 box23973_15_gram75
private theorem box23973_15_gram67_checked : box23973_15_gram67.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram67_run box23973_15_gram67_left_eq box23973_15_gram67_right_eq box23973_15_gram68_checked box23973_15_gram75_checked

def box23973_15_gram80 : Tree 12 := .split 0 0x0 1 2 (96593635421364) box23973_15_gram81 box23973_15_gram88
private theorem box23973_15_gram80_checked : box23973_15_gram80.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram80_run box23973_15_gram80_left_eq box23973_15_gram80_right_eq box23973_15_gram81_checked box23973_15_gram88_checked

def box23973_15_gram66 : Tree 12 := .split 0 0x0 0 7 (197192827538179) box23973_15_gram67 box23973_15_gram80
private theorem box23973_15_gram66_checked : box23973_15_gram66.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram66_run box23973_15_gram66_left_eq box23973_15_gram66_right_eq box23973_15_gram67_checked box23973_15_gram80_checked

def box23973_15_gram48 : Tree 12 := .split 0 0x0 1 2 (84673913838104) box23973_15_gram49 box23973_15_gram66
private theorem box23973_15_gram48_checked : box23973_15_gram48.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram48_run box23973_15_gram48_left_eq box23973_15_gram48_right_eq box23973_15_gram49_checked box23973_15_gram66_checked

def box23973_15_gram12 : Tree 12 := .split 0 0x0 0 7 (184686797426920) box23973_15_gram13 box23973_15_gram48
private theorem box23973_15_gram12_checked : box23973_15_gram12.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram12_run box23973_15_gram12_left_eq box23973_15_gram12_right_eq box23973_15_gram13_checked box23973_15_gram48_checked

def box23973_15_gram0 : Tree 12 := .split 21 0x32404253405143215021324021304253432132402130321042534321213032104251b041214021303210 0 7 (159674737204402) box23973_15_gram1 box23973_15_gram12
private theorem box23973_15_gram0_checked : box23973_15_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_start = true :=
  Tree.checkToFrom_split_eq box23973_15_gram0_run box23973_15_gram0_left_eq box23973_15_gram0_right_eq box23973_15_gram1_checked box23973_15_gram12_checked

def box23973_15 : CoherenceTree 12 := .box box23973_15_gram0

theorem box23973_15_checked : box23973_15.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23973_15_gram0)
    box23973_15_start_eq box23973_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
