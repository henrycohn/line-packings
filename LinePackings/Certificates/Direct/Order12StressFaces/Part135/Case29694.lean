module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Box09

/-! # Ordered-face row 29694

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29694 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box29694_0) (box29694_1)) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29694_2) (box29694_3)) (.split (207851678114774) (box29694_4) (box29694_5))) (.split (208959985835573) (.split (208590549928640) (box29694_6) (box29694_7)) (.split (209329421742506) (box29694_8) (box29694_9))))

theorem tree29694_checked : tree29694.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29694_0_checked box29694_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29694_2_checked box29694_3_checked) (CoherenceTree.withAngles_split_of box29694_4_checked box29694_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29694_6_checked box29694_7_checked) (CoherenceTree.withAngles_split_of box29694_8_checked box29694_9_checked))))

def case29694 : FaceCase 12 Order12.bounds tab12 where
  index := 29694
  code := ⟨"12 bcd,adef,aghi,ajkb,bHI,blg,cflh,cgKE,cEj,diL,dLH,fJKg",12,0xa05000201010040021048410400404145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x87d0c25,0x1569c5026,0x7ab9235,0x13095d636,0x39843,0x825c44,0x35e53,0x7a2254,0xa5e464,0x9daa74,0x32ca3,0x5dab3,0x756cc4,0xbd1ed4]⟩
  orientation := row29694Orientation
  cuts := row29694Cuts
  tree := tree29694
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29694_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
