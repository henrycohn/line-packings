module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Box07

/-! # Ordered-face row 30555

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30555 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30555_0) (box30555_1)) (.split (208221114021707) (.split (207482242207841) (box30555_2) (box30555_3)) (.split (208959985835573) (.split (208590549928640) (box30555_4) (box30555_5)) (.split (209329421742506) (box30555_6) (box30555_7))))

theorem tree30555_checked : tree30555.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30555_0_checked box30555_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30555_2_checked box30555_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30555_4_checked box30555_5_checked) (CoherenceTree.withAngles_split_of box30555_6_checked box30555_7_checked))))

def case30555 : FaceCase 12 Order12.bounds tab12 where
  index := 30555
  code := ⟨"12 bcd,aef,afgh,ahij,bkl,bIJc,cKLh,cgLd,dLF,dFk,ejG,eGHI",12,0xa8401084000840084041400401404045,[0x228404,0x338804,0x48a48c06,0xf3aa4616,0x1aca14,0x2bce14,0xa8d9025,0x9bc1635,0xcacd445,0x39843,0xb951a55,0x35e53,0x85dc64,0x92e064,0x7da274,0x8aa674,0xb36884,0xab2e94,0x3aec3,0x59ed3]⟩
  orientation := row30555Orientation
  cuts := row30555Cuts
  tree := tree30555
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
