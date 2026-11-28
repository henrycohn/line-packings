module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Box13

/-! # Ordered-face row 29682

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29682 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box29682_0) (box29682_1)) (.split (206004498580110) (.split (205635062673177) (box29682_2) (box29682_3)) (.split (206373934487043) (box29682_4) (box29682_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29682_6) (box29682_7)) (.split (207851678114774) (box29682_8) (box29682_9))) (.split (208959985835573) (.split (208590549928640) (box29682_10) (box29682_11)) (.split (209329421742506) (box29682_12) (box29682_13))))

theorem tree29682_checked : tree29682.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29682_0_checked box29682_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29682_2_checked box29682_3_checked) (CoherenceTree.withAngles_split_of box29682_4_checked box29682_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29682_6_checked box29682_7_checked) (CoherenceTree.withAngles_split_of box29682_8_checked box29682_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29682_10_checked box29682_11_checked) (CoherenceTree.withAngles_split_of box29682_12_checked box29682_13_checked))))

def case29682 : FaceCase 12 Order12.bounds tab12 where
  index := 29682
  code := ⟨"12 bcd,adef,aghi,ajkb,bHI,blg,cfJK,cKE,cEL,dLGk,djGH,fIJ",12,0x281001281002040021008410400404145,[0x4628405,0xd2bc0806,0x8c03,0x1c613,0x35b4a15,0xb1b4ce16,0x87d0c25,0xab45025,0x7ab9235,0x985d635,0x755844,0x825c44,0x6d1e54,0x7a2254,0x52463,0x4ea73,0x64eca4,0xbc9ab4,0x566c3,0x4a8d3]⟩
  orientation := row29682Orientation
  cuts := row29682Cuts
  tree := tree29682
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29682_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
