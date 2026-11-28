module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14

/-! # Ordered-face row 29715

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29715 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box29715_0) (.split (204896190859312) (box29715_1) (box29715_2))) (.split (206004498580110) (.split (205635062673177) (box29715_3) (box29715_4)) (.split (206373934487043) (box29715_5) (box29715_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29715_7) (box29715_8)) (.split (207851678114774) (box29715_9) (box29715_10))) (.split (208959985835573) (.split (208590549928640) (box29715_11) (box29715_12)) (.split (209329421742506) (box29715_13) (box29715_14))))

theorem tree29715_checked : tree29715.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29715_0_checked (CoherenceTree.withAngles_split_of box29715_1_checked box29715_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29715_3_checked box29715_4_checked) (CoherenceTree.withAngles_split_of box29715_5_checked box29715_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29715_7_checked box29715_8_checked) (CoherenceTree.withAngles_split_of box29715_9_checked box29715_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29715_11_checked box29715_12_checked) (CoherenceTree.withAngles_split_of box29715_13_checked box29715_14_checked))))

def case29715 : FaceCase 12 Order12.bounds tab12 where
  index := 29715
  code := ⟨"12 bcd,adef,aghi,ajkb,bHIf,belg,cfl,cKE,cEj,diL,dLH,fJKg",12,0xa05000201010040021008410410404145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x87d0c25,0x29023,0x7ab9235,0x25633,0xead9845,0x825c44,0xdbd1e55,0x7a2254,0xa5e464,0x9daa74,0xab4e285,0x1095d695,0x32ca3,0x5dab3]⟩
  orientation := row29715Orientation
  cuts := row29715Cuts
  tree := tree29715
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
