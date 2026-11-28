module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Box15

/-! # Ordered-face row 30233

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30233 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30233_0) (box30233_1)) (.split (204896190859312) (box30233_2) (box30233_3))) (.split (206004498580110) (.split (205635062673177) (box30233_4) (box30233_5)) (.split (206373934487043) (box30233_6) (box30233_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30233_8) (box30233_9)) (.split (207851678114774) (box30233_10) (box30233_11))) (.split (208959985835573) (.split (208590549928640) (box30233_12) (box30233_13)) (.split (209329421742506) (box30233_14) (box30233_15))))

theorem tree30233_checked : tree30233.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30233_0_checked box30233_1_checked) (CoherenceTree.withAngles_split_of box30233_2_checked box30233_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30233_4_checked box30233_5_checked) (CoherenceTree.withAngles_split_of box30233_6_checked box30233_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30233_8_checked box30233_9_checked) (CoherenceTree.withAngles_split_of box30233_10_checked box30233_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30233_12_checked box30233_13_checked) (CoherenceTree.withAngles_split_of box30233_14_checked box30233_15_checked))))

def case30233 : FaceCase 12 Order12.bounds tab12 where
  index := 30233
  code := ⟨"12 bcd,aef,afg,aghi,bjH,bklc,cJhd,dgEK,dKL,eLG,fHI,fIJ",12,0x281000a10002100004049001401404045,[0x228404,0x330804,0x912bc0c07,0x1e369a4617,0x1aca14,0x2b4e14,0xaa3d025,0x9755635,0xc9d9445,0xbbc9a55,0x39863,0x855c64,0x35e73,0x7d2274,0x7b6484,0x9b1c94,0xb468a4,0xac2eb4]⟩
  orientation := row30233Orientation
  cuts := row30233Cuts
  tree := tree30233
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
