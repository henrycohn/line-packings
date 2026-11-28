module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Box08

/-! # Ordered-face row 20986

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree20986 : CoherenceTree 12 := .split (206743370393976) (box20986_0) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box20986_1) (box20986_2)) (.split (207851678114774) (box20986_3) (box20986_4))) (.split (208959985835573) (.split (208590549928640) (box20986_5) (box20986_6)) (.split (209329421742506) (box20986_7) (box20986_8))))

theorem tree20986_checked : tree20986.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box20986_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20986_1_checked box20986_2_checked) (CoherenceTree.withAngles_split_of box20986_3_checked box20986_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20986_5_checked box20986_6_checked) (CoherenceTree.withAngles_split_of box20986_7_checked box20986_8_checked))))

def case20986 : FaceCase 12 Order12.bounds tab12 where
  index := 20986
  code := ⟨"12 bcd,adef,afgh,aieb,bdGH,bjc,ckE,cEl,dlJK,fLIk,gjI,hJi",12,0x250001840020400004008408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x152bbd026,0x1d233,0x12eb4d636,0xca49445,0x725844,0xb9d5a55,0x6a1e54,0x86d6065,0x11a31275,0x56703,0x4ed03,0x5e513,0x4a913]⟩
  orientation := row20986Orientation
  cuts := row20986Cuts
  tree := tree20986
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree20986_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
