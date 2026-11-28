module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case21430 : FaceCase 12 Order12.bounds tab12 where
  index := 21430
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfkI,cIJl,dGHje,eiHL,fLg,hJK",12,0xa10000050018100a14000410401444145,[0x228404,0x341b5b38808,0x8c03,0x1c613,0x1aca14,0x2bef4644e18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x31443,0x745844,0x2da53,0x6c1e54,0x22063,0x45273,0x4a083,0x46693,0x328a3,0x55ab3,0x4e2e3,0x5a6e3,0x424f3,0x4aef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨16, [6, 13, 15, 18, 8], 1⟩,
    .sector ⟨16, [13, 15, 18, 8, 6], 3⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 3 0x604360818041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21431 : FaceCase 12 Order12.bounds tab12 where
  index := 21431
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cfkI,cIl,dGHje,eiL,fLg,hJK",12,0xa10000050010100a14000410401444145,[0x228404,0x341b5b38808,0x8c03,0x1c613,0x1aca14,0x2bef4644e18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x31443,0x745844,0x2da53,0x6c1e54,0x22063,0x45273,0x4a083,0x46693,0x328a3,0x55ab3,0xb4e2e4,0x84aef4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨16, [6, 13, 15, 18, 8], 1⟩,
    .sector ⟨16, [13, 15, 18, 8, 6], 3⟩,
    .fan ⟨6,16,8,2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 3 0x604360818041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21445 : FaceCase 12 Order12.bounds tab12 where
  index := 21445
  code := ⟨"12 bcd,adef,afgh,aieb,bdij,bkgc,cflh,cgli,dhKe,eKL,fIJ,gJh",12,0x214002810000100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x5522fbc9028,0x1d233,0x4cece855638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x956084,0x8d2694,0xcb4e8a5,0x1595dab5,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨14, [12, 22, 16, 4], 2⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21452 : FaceCase 12 Order12.bounds tab12 where
  index := 21452
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,cEl,clji,dhe,ehK,fLJ,gKh",12,0x814002010004100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bb5026,0x1d233,0x12cb55636,0x1899d1446,0x759844,0x175921a56,0x6dde54,0x22063,0x45273,0x93a084,0x8be694,0x956ce4,0xbd26f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 3⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨14, [4, 22, 18, 16], 2⟩]
  tree := .box (.close 5 0x63523291635165312160)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21453 : FaceCase 12 Order12.bounds tab12 where
  index := 21453
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,cEl,clji,dhje,eihK,fLJ,gKh",12,0x814002010014100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x154bb5026,0x1d233,0x12cb55636,0x1899d1446,0x759844,0x175921a56,0x6dde54,0x22063,0x45273,0x4a083,0x46693,0x424e3,0x956ce4,0x4e2f3,0xbd26f4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 3⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨14, [4, 22, 18, 16], 2⟩]
  tree := .box (.close 5 0x63523291635165312160)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21460 : FaceCase 12 Order12.bounds tab12 where
  index := 21460
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,ckE,clji,dhje,eihl,fLg,hKj",12,0x910000050014100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x552ef2b5028,0x1d233,0x4b08eb55638,0x651444,0x5d5a54,0x22063,0x45273,0x4a083,0xdada485,0x13bd1895,0x46693,0x424e3,0x4ace3,0x4e2f3,0x5e6f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 3⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨14, [4, 22, 18, 16], 2⟩]
  tree := .box (.close 5 0x63523291635165312160)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21461 : FaceCase 12 Order12.bounds tab12 where
  index := 21461
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,ckEh,cgl,dle,elK,fJg,hji",12,0x150002050000100014040408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552777b5028,0x1d233,0x4b1d6955638,0x651444,0x39843,0x5d5a54,0x35e53,0x22063,0x45273,0x95a084,0x6d6484,0x9d1894,0x8de694]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨8, [16, 18, 13, 2, 6], 2⟩,
    .sector ⟨8, [18, 13, 2, 6, 16], 1⟩,
    .sector ⟨12, [20, 9, 14, 4], 2⟩,
    .sector ⟨12, [9, 14, 4, 20], 1⟩,
    .sector ⟨20, [10, 19, 12], 1⟩,
    .sector ⟨22, [14, 18, 16], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 14 0x65405497508697a59765856460545493956350636351804185316531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21462 : FaceCase 12 Order12.bounds tab12 where
  index := 21462
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,ckEh,cgl,dlje,eilK,fJg,hji",12,0x150002050010100014040408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552777b5028,0x1d233,0x4b1d6955638,0x651444,0x39843,0x5d5a54,0x35e53,0x22063,0x45273,0x4a083,0x6d6484,0x9d1894,0x46693,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [10, 12, 14, 0], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [6, 16, 18, 13, 2], 3⟩,
    .sector ⟨8, [18, 13, 2, 6, 16], 1⟩,
    .sector ⟨12, [4, 20, 9, 14], 2⟩,
    .sector ⟨14, [4, 12, 22], 2⟩,
    .sector ⟨16, [6, 22, 18, 8], 1⟩,
    .sector ⟨20, [10, 19, 12], 1⟩,
    .fan ⟨16,18,8,6⟩,
    .fan ⟨18,8,16,22⟩]
  tree := .box (.close 6 0xb394b35454939563b5426531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21463 : FaceCase 12 Order12.bounds tab12 where
  index := 21463
  code := ⟨"12 bcd,adef,afgh,aieb,bdijG,bkc,ckJE,cli,dhe,elKG,fLJg,hKj",12,0x910002050002100414000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x552ef2b5028,0x1d233,0x4b08eb55638,0x651444,0x5d5a54,0x22063,0x45273,0x12b3a085,0x36483,0x4d893,0x117de695,0x4e8c3,0x564d3,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 3⟩,
    .sector ⟨8, [2, 6, 16, 18, 13], 4⟩,
    .sector ⟨8, [16, 18, 13, 2, 6], 1⟩,
    .sector ⟨12, [4, 20, 19, 9], 2⟩,
    .sector ⟨20, [10, 23, 19, 12], 2⟩,
    .sector ⟨20, [10, 23, 19, 12], 3⟩]
  tree := .box (.close 6 0x906290529081506190418041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21466 : FaceCase 12 Order12.bounds tab12 where
  index := 21466
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,bgc,cfJK,cKl,dle,elG,eGH,hji",12,0x150000284002100014000410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x532777d1028,0x1d233,0x4d5d6935638,0x31443,0x755844,0x2da53,0x6d1e54,0x22063,0x45273,0x95a084,0xa36484,0x8de694,0x9b2a94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨8, [16, 18, 20, 2, 6], 1⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 4 0x8094906290418041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21467 : FaceCase 12 Order12.bounds tab12 where
  index := 21467
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,bgc,cfJK,cKl,dlje,eilG,eGH,hji",12,0x150000284012100014000410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x532777d1028,0x1d233,0x4d5d6935638,0x31443,0x755844,0x2da53,0x6d1e54,0x22063,0x45273,0x4a083,0xa36484,0x46693,0x9b2a94,0x4ad03,0x5e713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨10, [2, 12, 4], 1⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .sector ⟨18, [16, 22, 13, 8], 2⟩,
    .sector ⟨20, [8, 13, 15], 1⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 6 0x906290816081904180416140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21475 : FaceCase 12 Order12.bounds tab12 where
  index := 21475
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,blc,cKh,cgji,dhe,ehL,eLG,fJK",12,0xa01000084004100414040400401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0xcad9445,0x39843,0xbbd1a55,0x35e53,0x22063,0x45273,0x93a084,0xa5e484,0x8be694,0x9daa94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 4⟩,
    .sector ⟨8, [6, 16, 18, 20, 2], 2⟩,
    .sector ⟨8, [6, 16, 18, 20, 2], 3⟩,
    .sector ⟨8, [18, 20, 2, 6, 16], 1⟩,
    .sector ⟨12, [21, 14, 4], 1⟩,
    .sector ⟨16, [6, 14, 8], 1⟩,
    .sector ⟨22, [10, 19, 21], 1⟩,
    .sector ⟨22, [10, 19, 21], 2⟩]
  tree := .box (.close 6 0x93a5a395a97595a3a753a531)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
